"""U4, Q303. After the independent replay, compare outputs and check
the closest small witness and the page's deliberately weak row by powers.
"""
from pathlib import Path
from fractions import Fraction
import subprocess
import sys
assert __debug__
root=Path('../..')
def rows(name):
    return [l.split() for l in Path(name).read_text().splitlines()]
u=rows("endpoint.log")
x=rows(root/"Q303_CEILING_XF3.txt")
def group(table,key):
    return [r for r in table if r[0]==key]
def match(a,b,count):
    assert a==b and len(a)==count,(a,b)
    print("MATCH",count)
assert (root/"Q303_CEILING_XF3.txt").read_bytes()==subprocess.check_output(
    [sys.executable,'-B','Q303_CEILING_XF3.py','--arithmetic'],cwd=root)
print('XF3 arithmetic identical to transcript')
match([r[1:6]+[r[11]] for r in group(u,'obstruction')],
      [r[1:6]+[r[7]] for r in group(x,'RESIDUE')],6)
match([[r[5],r[7],r[10],r[11],r[13]] for r in group(u,'retained')[1:]],
      [['None' if r[2]=='unlimited' else r[2],r[4],r[12],r[14],r[16]]
       for r in group(x,'LOWER')],2)
assert group(u,'retained')[0][10:12]==group(x,'FILED')[0][-3::2]
assert group(u,'H96,')[0][-2:]==group(x,'CEIL')[0][-2:]
match([[r[i] for i in [1,2,3,5,6,10,12,14]] for r in group(u,'band')],
      [[r[i] for i in [1,2,4,6,8,10,12,14]] for r in group(x,'BAND')],10)
d=group(u,'determinant')[0]
assert d[3:5]+d[-2:]==[group(x,'ONLY')[0][i] for i in [2,3,5,7]]
match([[r[i] for i in [1,3,7,10]] for r in group(u,'CONTROL')[:4]],
      [[r[i] for i in [1,2,3,5]] for r in group(x,'SIGNED')],4)
assert group(u,'CONTROL')[-1][-2:]==group(x,'CONTROL')[-1][-2:]==["1","0"]
print('residues, minima, capacities, pair and controls agree')
B=1<<64
def value(b,m,a,u,left):
    h=m+(a*u if left else 0)
    T=(1-2**(a-1))*((2**(a*u)-3**u)//(2**a-3))
    return Fraction((T*pow(3,-b if left else -b-u,1<<h))%(1<<h),1<<h)
U=value(493,1088,12,38,True)
V=value(493,1088,2,46,False)
l,r=int(U*B),int(V*B)
score=(l+r+3)%B
assert score==1197543308 and score-(1<<30)-4==123801480
print("tight witness via powers",l,r,score,"scaled exact sum floored",int(B*((U+V)%1)))
v=value(3,84,2,29,False)
assert 0<v<=Fraction(1,128)
print("both weak (80,4) rows hit at r=3 via (2,29)",int(v*(1<<84)),"<=",1<<77)
parts=Path('word_replay.log').read_bytes().splitlines(keepends=True)
good=[line for line in parts if line.startswith(b'PASS ')]
assert len(good)==107 and b''.join(good)==(root/'Q303_CEILING_XF3.parts').read_bytes()
assert sum(line.startswith(b'SMALL ') for line in parts)==46
assert parts[-1].startswith(b'TOTAL small 33867452 11852083 large 4101033748 2628498912 ')
print('107 generated receipts byte-identical',parts[-1].decode().strip())
