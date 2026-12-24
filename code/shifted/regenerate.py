"""Regenerate all row 8 witnesses. Use a new output file and an explicit worker count."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import replay


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('binary', type=Path)
    ap.add_argument('output', type=Path)
    ap.add_argument('--workers', type=int, required=True)
    opt = ap.parse_args()
    if opt.workers<1:
        ap.error('positive worker count required')
    binary = opt.binary.resolve()

    def scan(i):
        a = i*replay.WIDTH
        b = min(a+replay.WIDTH, replay.Q)
        record = subprocess.check_output([str(binary),'8',str(a),str(b),'count'])
        replay.require(record.endswith(b'\n'), 'missing newline')
        replay.parse(record[:-1],i)
        return record

    with opt.output.open('xb') as f, ThreadPoolExecutor(max_workers=opt.workers) as pool:
        for i in range(0,replay.N,512):
            f.writelines(pool.map(scan, range(i,min(i+512,replay.N))))
            f.flush()
            print(min(i+512,replay.N), 'of', replay.N, flush=True)
    replay.replay(opt.output)


if __name__ == '__main__':
    main()
