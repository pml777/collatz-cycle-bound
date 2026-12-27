"""Verify every small certificate interval and regenerate every large part."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import argparse
import sys
import Q301_COVER_XF3 as early
import Q303_CEILING_XF3 as full

if not __debug__:
    raise RuntimeError("Enable Python assertions")

def build(name, destination):
    src = Path(__file__).with_name(name+'.cpp')
    run(['g++','-std=c++17','-O3','-Wall','-Wextra',str(src),'-lgmpxx','-lgmp',
         '-o',str(destination)], check=True)

def verify(work, jobs):
    small, large = work/'small', work/'large'
    build('Q301_COVER_XF3', small)
    build('Q303_CEILING_XF3', large)
    base = full.BASE
    cert = base.with_suffix('.cert')
    grid = early.read(cert, small)
    assert len(grid) == 46
    # Reject known collisions of each type before checking the supplied rows.
    for t in (1, 4):
        bad = run([large], input=f'{t} 80 4 1\n', text=True, capture_output=True)
        assert bad.returncode == 1 and 'HIT' in bad.stderr
    receipt = base.with_suffix('.parts').read_bytes()
    rows = full.later(None)  # partition and word counts only
    assert len(rows) == 34
    parts = receipt.splitlines(keepends=True)
    assert len(parts) == 107
    def task(i):
        # Only the row, width and inclusive block indices reach the executable.
        request = b' '.join(parts[i].split()[1:7])+b'\n'
        r = run([large],input=request,stdout=-1,check=True)
        if r.stdout != parts[i]:
            raise RuntimeError(f'Large part {i+1} differs from its receipt')
        return i, r.stdout
    def cost(i):
        fields = parts[i].split()
        return int(fields[8])+3*int(fields[9])
    order = sorted(range(len(parts)),key=cost,reverse=True)
    out = [None]*len(parts)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for j,(i,result) in enumerate(pool.map(task,order),1):
            out[i] = result
            if j == len(parts) or j%10 == 0:
                print(f'Checked {j} of {len(parts)} large parts',flush=True)
    assert b''.join(out) == receipt
    full.conclusion(grid+rows)
    print('All certificates verified, including 7,989 small intervals and 6,216 large blocks.')

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--jobs',type=int,default=1)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('Use a positive number of jobs')
    with TemporaryDirectory() as work:
        verify(Path(work),args.jobs)
