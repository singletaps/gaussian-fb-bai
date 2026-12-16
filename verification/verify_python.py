"""Run the Python checks with one interpreter, from any directory."""
from pathlib import Path
import argparse
import subprocess
import sys


def main():
    if not __debug__:
        raise SystemExit("Remove -O and PYTHONOPTIMIZE before verifying.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fast", action="store_true", help="skip Theorem 5")
    parser.add_argument("--stress", "--with-stress-test", action="store_true", help="add a numerical diagnostic")
    opts = parser.parse_args()
    folder = Path(__file__).resolve().parent
    for script in ("check_release.py", "base/verify_gaussian.py", "base/verify_reference.py",
                   "base/test_game.py", "small_k/verify_all_theorems.py"):
        command = [sys.executable, "-B", "-X", "utf8", "-u", str(folder / script)]
        if script.startswith("small_k/"):
            if opts.fast:
                command.append("--fast")
            if opts.stress:
                command.append("--stress")
        subprocess.run(command, check=True, cwd=folder.parent)


if __name__ == "__main__":
    main()
