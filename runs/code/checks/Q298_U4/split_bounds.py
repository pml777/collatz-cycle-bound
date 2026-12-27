"""Charge and tail comparisons for the independent replay."""
from fractions import Fraction as Q
import independent as u

F,S,B,R=u.F,u.S,u.B,u.R
def price(G,b,l):
    assert 1<=l<=G//2
    return 2*(l-1)+Q(2*(G//2-l+1),1<<(b-70))

def check_tail(G):
    # g > 2^(-11-14(n+2)), H=1+G/g < 2^b-1, P<2.
    assert 1<=G//2<=200 and G*S<F*u.L2
    assert u.L3*2048>1200*S and (512-G)*(1<<11)>2
    assert 41*B < 100*(2*B-u.a) and 58*B < 100*(u.a-B-1)
    assert Q(100,41)*(Q(100,58)+1)<600
    n=160
    assert 600*(21+14*(n+2))*317**200 < (1<<n)*200**200
    assert 21+14*(n+3)<2*(21+14*(n+2))

