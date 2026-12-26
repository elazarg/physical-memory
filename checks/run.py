"""Run the project's finite checks. Each check has its own Python process."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
import subprocess
import sys
from time import monotonic

SCRIPTS = {p.stem.removesuffix('_check'): p for p in Path('checks').glob('*_check.py')}
SCRIPTS['check'] = Path('checks/check.py')
FULL = {'compact', 'forward', 'line', 'minimal', 'places', 'short'}


def run(name, slow):
    args = ['--full'] if slow and name in FULL else []
    start = monotonic()
    result = subprocess.run([sys.executable, '-B', str(SCRIPTS[name]), *args],
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    status = 'FAIL' if result.returncode else 'ok'
    line = f"{status:4} {monotonic() - start:6.1f}s  {name} {' '.join(args)}".rstrip()
    if result.returncode:
        line += '\n' + result.stdout.rstrip()
    print(line, flush=True)
    return result.returncode


def main():
    if not __debug__:
        sys.exit('Checks rely on assertions. Unset PYTHONOPTIMIZE and run without -O.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--slow', action='store_true', help='enable full enumerations and ladder')
    parser.add_argument('--list', action='store_true', help='show selected tests and exit')
    parser.add_argument('-j', '--jobs', type=int, default=2, help='parallel processes (default 2)')
    parser.add_argument('names', nargs='*', help='optional names, e.g. "table closed"')
    opts = parser.parse_args()
    if opts.jobs < 1:
        parser.error('jobs must be positive')
    names = opts.names or sorted(n for n in SCRIPTS if opts.slow or n != 'ladder')
    unknown = set(names) - SCRIPTS.keys()
    if unknown:
        parser.error('unknown checks: ' + ', '.join(sorted(unknown)))
    if opts.list:
        for name in names:
            print(name + (' --full' if opts.slow and name in FULL else ''))
        return 0
    with ThreadPoolExecutor(max_workers=opts.jobs) as pool:
        tasks = [pool.submit(run, name, opts.slow) for name in names]
        failed = sum(task.result() != 0 for task in as_completed(tasks))
    print(f'{len(names) - failed}/{len(names)} checks passed')
    return int(bool(failed))


if __name__ == '__main__':
    sys.exit(main())
