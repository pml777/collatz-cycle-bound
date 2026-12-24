"""Direct Python oracle over four short row 8 pieces. No jump table or grouped mask."""
from hashlib import sha256
from pathlib import Path
from math import comb
import subprocess
import sys
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent))
from arithmetic import U,D,Q,C,SEED,require

def step(x):
    return (3*x+1)//2 if x%2 else x//2

def coefficients(j):
    acc,p=C,SEED
    while j:
        if j%2:
            acc=acc*p//C
        j//=2
        p=p*p//C
    result=[]
    for _ in range(4):
        result.append(acc*D*U//C)
        acc=acc*(SEED-C)//C
    return result

def check(binary,j):
    a=j//8192*8192
    b=min(a+8192,Q)
    coeff=coefficients(a)
    expected=[]
    wide=0
    for pos in range(a,b):
        base=sum(t*comb(pos-a,i) for i,t in enumerate(coeff))
        for k in range(11):
            g=3**k*base
            x=g//U+2
            if x%6 not in (1,5):
                continue
            y,p=x,1
            for i in range(1,17):
                p*=3 if y%2 else 1
                y=step(y)
                if (y-2)*U*2**i <= g*p:
                    break
            else:
                y,t=x,0
                while y>=D:
                    stride=12 if y<2**120 and t<=65524 else 1
                    for _ in range(stride):
                        y=step(y)
                    t+=stride
                    require(t<=65536,'time limit')
                expected.append((pos,k,x,t,y))
                wide+=3**k*(base%U)>=2**64
    lines=subprocess.check_output([str(binary),'8',str(a),str(b),'detail']).splitlines()
    require(wide>0 and [tuple(map(int,x.split())) for x in lines[:-1]]==expected,'tuple mismatch')
    hdr=lines[-1].split()
    require(int(hdr[4])==len(expected) and tuple(map(int,hdr[-2:]))==
            tuple(sum(v[i] for v in expected)%2**64 for i in (2,4)), 'summary')
    print(a,b,len(expected),wide,sha256(b'\n'.join(lines[:-1])+b'\n').hexdigest())

if __name__=='__main__':
    for pos in (0,Q//3,17*Q//23,Q-1):
        check(Path(sys.argv[1]).resolve(),pos)
