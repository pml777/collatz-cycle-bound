"""Check the row 8 transcript, including the five independently recomputed samples.

Replaying a record checks its structure and its match with the published record.
Recomputing the underlying trajectories is a separate native calculation.
"""
from pathlib import Path
from hashlib import sha256
import json
import sys
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import arithmetic

Q = arithmetic.Q
WIDTH = 2**28
N = (Q+WIDTH-1)//WIDTH
U64 = 2**64
DEFAULT = HERE.parent/"certificates"/"row8.txt"
require = arithmetic.require


def parse(line, index):
    parts = line.split()
    require(len(parts)==21 and parts[0]==b'chunk', 'invalid field count or label')
    nums = tuple(map(int, parts[1:]))
    require(min(nums)>=0 and line == b'chunk '+b' '.join(str(x).encode() for x in nums),
            'non-canonical or negative integer')
    a, b, issued, tests = nums[:4]
    levels = nums[4:15]
    calls, last, large, sx, sy = nums[15:]
    require(0<=index<N and a==WIDTH*index and b==min(a+WIDTH,Q), 'interval')
    require(0<min(levels)<=max(levels)<=b-a and sum(levels)==tests, 'level counts')
    require(tests<=issued<=11*(b-a) and large<=tests, 'selection counts')
    require(0<last<=65536 and max(tests,last)<=calls<=tests*last, 'horizon')
    require(large or (last%12==0 and calls%12==0), 'jump size')
    require(max(sx,sy)<U64, 'sum range')
    return nums


def samples():
    text = (HERE/'samples.txt').read_bytes().splitlines()
    require(len(text)==5, 'sample count')
    result = {}
    for idx, line in zip((0,N-1,N//3,N//2,385),text):
        nums = parse(line,idx)
        require((nums[17]>0)==(idx==385), 'large path')
        result[idx]=line
    return result


def summarize(data):
    require(data.endswith(b'\n'), 'missing final newline')
    lines = data[:-1].split(b'\n')
    require(len(lines)==N, 'incomplete or duplicated chunks')
    selected = samples()
    acc = [0]*20
    for i, line in enumerate(lines):
        nums = parse(line,i)
        if i in selected:
            require(line==selected[i], 'independent record mismatch')
        if i<385:
            require(nums[17]==0, 'first large path')
        for k in range(2,20):
            acc[k] = max(acc[k],nums[k]) if k==16 else acc[k]+nums[k]
    return dict(sha256=sha256(data).hexdigest(), positions=Q, addresses=11*Q, chunks=N,
                issued=acc[2], descents=acc[3], levels=acc[4:15], calls=acc[15],
                latest=acc[16], large=acc[17], start_sum=acc[18]%U64, end_sum=acc[19]%U64)


def controls():
    row = samples()[0]
    wrong = []
    for pos,val in [(0,1),(1,WIDTH-1),(2,0),(3,1),(4,0),(15,0),(16,65537),
                    (17,WIDTH*11),(18,U64),(19,-1)]:
        fields = row.split()
        fields[pos+1] = str(val).encode()
        wrong.append(b' '.join(fields))
    for line in wrong:
        try:
            parse(line,0)
        except ValueError:
            continue
        raise RuntimeError('damaged record passed')
    try:
        summarize(row+b'\n')
    except ValueError:
        pass
    else:
        raise RuntimeError('accepted a partial record set')
    print('Rejected ten damaged records and an incomplete transcript.')


def replay(path):
    arithmetic.check()
    controls()
    result = summarize(path.read_bytes())
    require(result == json.loads((HERE/'totals.json').read_text()), 'totals or SHA-256 mismatch')
    print(json.dumps(result, indent=2))
    print('All ordered row 8 records and five independently recomputed samples agree.')


if __name__ == '__main__':
    require(len(sys.argv) in (1,2), 'optional argument is an ordered transcript')
    replay(DEFAULT if len(sys.argv)==1 else Path(sys.argv[1]))
