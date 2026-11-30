#!/usr/bin/env python3
"""Record the elapsed time and child-process resources of a build."""

import json
from pathlib import Path
import resource
import subprocess
import sys
import time


def main():
    output, *command = sys.argv[1:]
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    started = time.monotonic()
    result = subprocess.run(command, check=False)
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    rss_factor = 1 if sys.platform == "darwin" else 1024
    measurements = {
        "command": command,
        "return_code": result.returncode,
        "elapsed_seconds": round(time.monotonic() - started, 3),
        "user_cpu_seconds": round(after.ru_utime - before.ru_utime, 3),
        "system_cpu_seconds": round(after.ru_stime - before.ru_stime, 3),
        "peak_child_rss_bytes": after.ru_maxrss * rss_factor,
        "peak_child_rss_scope": "Largest process reported by getrusage, without aggregating concurrent workers.",
    }
    Path(output).write_text(json.dumps(measurements, indent=2) + "\n", encoding="utf-8")
    return result.returncode if result.returncode >= 0 else 128 - result.returncode


if __name__ == "__main__":
    sys.exit(main())
