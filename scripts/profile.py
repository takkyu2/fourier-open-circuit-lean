"""Run verify.sh once, observing just its descendants under Linux /proc."""

import json
from pathlib import Path
import resource
import subprocess
import tempfile
import time


def processes(pid):
    todo = [str(pid)]
    seen = set()
    while todo:
        key = todo.pop()
        if key in seen:
            continue
        seen.add(key)
        root = Path("/proc") / key
        try:
            for file in (root / "task").glob("*/children"):
                try:
                    todo.extend(file.read_text().split())
                except OSError:
                    pass
            name = (root / "comm").read_text().strip()
            try:
                data = (root / "smaps_rollup").read_text().splitlines()
            except PermissionError:
                yield name, None
                continue
            usage = {}
            for line in data:
                if line.startswith(("Pss:", "Rss:")):
                    usage[line[:3]] = int(line.split()[1])
            if "Pss" in usage and "Rss" in usage:
                yield name, usage
        except OSError:
            # Exiting processes can disappear even while reading a snapshot.
            continue


def main():
    base = Path(".lake/audit")
    base.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="profile.", dir=base))
    print(work, flush=True)
    report = {"samples": 0, "max_sum_pss_kib": 0, "max_sum_rss_kib": 0}
    members = {}
    report["utc_start"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    start = time.monotonic()
    with (work / "verify.log").open("xb") as out:
        child = subprocess.Popen(["scripts/verify.sh"], stdin=subprocess.DEVNULL,
                                 stdout=out, stderr=subprocess.STDOUT)
        while child.poll() is None:
            now = round(time.monotonic() - start, 2)
            total = {"Pss": 0, "Rss": 0}
            for name, usage in processes(child.pid):
                entry = members.setdefault(name, {"first_s": now, "max_rss_kib": 0})
                entry["last_s"] = now
                if usage is None:
                    entry["denied"] = entry.get("denied", 0) + 1
                    continue
                entry["max_rss_kib"] = max(entry["max_rss_kib"], usage["Rss"])
                for k in total:
                    total[k] += usage[k]
            for key, val in total.items():
                k = "max_sum_" + key.lower() + "_kib"
                report[k] = max(report[k], val)
            report["samples"] += 1
            try:
                child.wait(timeout=1)
            except subprocess.TimeoutExpired:
                pass
    report.update(elapsed_s=round(time.monotonic() - start, 2), status=child.returncode,
                  max_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
                  members=members)
    data = json.dumps(report, sort_keys=True, indent=2)
    (work / "resources.json").write_text(data + "\n")
    print(data)
    raise SystemExit(child.returncode)


if __name__ == "__main__":
    main()
