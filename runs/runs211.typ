#let title = "At least 211 runs of equal halving counts in every nontrivial positive Collatz cycle"
#set document(title: title, author: "P. Levchenko", date: datetime(year: 2026, month: 12, day: 26))
#let ink = rgb("#123e53")

#set page(paper: "a4", margin: (x: 24mm, top: 24mm, bottom: 23mm),
  header: context if counter(page).get().first() > 1 [
    #set text(size: 9pt, fill: ink)
    P. Levchenko #h(1fr) Runs of equal halving counts
    #v(-5pt)
    #line(length: 100%, stroke: 0.4pt + rgb("#9db2ba"))
  ],
  footer: context [
    #set text(size: 9pt, fill: ink)
    26 December 2026 #h(1fr) #counter(page).display("1 / 1", both: true)
  ])
#set text(font: "Libertinus Serif", size: 11.6pt, lang: "en")
#set par(justify: true, leading: .62em, spacing: .78em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(fill: ink, size: 15pt)
#show link: set text(fill: ink)
#show raw: set text(font: "DejaVu Sans Mono", size: 8.3pt)
#set math.equation(numbering: none)
#show math.equation.where(block: true): set block(above: .68em, below: .68em)
#let tag(n) = text(size: .9em, fill: ink)[(#n)]
#let claim(body) = block(width: 100%, fill: rgb("#edf4f6"), inset: 9pt,
    stroke: (left: 1.5pt + ink), body)
#let url = "https://github.com/pml777/collatz-cycle-bound/releases/tag/runs-211"
#let rs(n) = link("https://rstation.ai/problems/collatz/papers/" + str(n))[rStation #n]

#align(center)[
  #text(19pt, weight: "bold", fill: ink)[At least 211 runs of equal halving counts \ in every nontrivial positive Collatz cycle]
  #v(5pt)
  #text(13pt)[P. Levchenko] \ 26 December 2026
]
#v(3pt)
*Abstract.* Record how many times each odd step in a Collatz cycle is followed by division by two. Group equal consecutive entries, including across the end of the list. We exclude every budget up to 210 such groups. A logarithmic estimate forces several rising runs to start low. A congruence bounds the total length of two rises separated by one or two constant descents. Together with a bound on the final descent this limits how many odd steps fit between the low starts. We use the reported verification below $2^71$ and a published logarithmic separation estimate. The #link(url)[accompanying computation and Lean deduction] have separate roles described in §6.

= The count and the result

On the odd terms of a positive cycle in least period, write
$ 2^(a_i) x_(i+1) = 3x_i+1, quad a_i = nu_2(3x_i+1), quad 0≤i<k, quad x_k=x_0. $
The number $a_i$ counts *all* halvings up to the next odd term. Let $R$ be the number of maximal cyclic blocks of equal $a_i$, as in Luca \[1, (1.2)\]. If the list is nonconstant, $R$ is the number of indices with $a_i≠a_(i-1)$, read modulo $k$. A constant list counts as one run. The trivial odd cycle $(1)$ has list $(2)$.

#claim[*Theorem.* Under the convergence verification for positive starts below $2^71$, every positive Collatz cycle other than the trivial one satisfies $R ≥ 211$. There is no upper limit on the halving counts in this assertion.]

*Worked example.* To see a longer list on an actual cycle, use the auxiliary rule $3x-1$ only for this example. Its odd terms are
$ 17 → 25 → 37 → 55 → 41 → 61 → 91 → 17. $
The two descents follow from $3·55-1=4·41$ and $3·91-1=16·17$. Reading the counts from 17 gives the four blocks
#align(center)[
  #set table(stroke: none, inset: (x: 8pt, y: 3pt), align: center)
  #table(columns: 5, fill: (x, y) => if calc.odd(x) { rgb("#edf4f6") },
  [*Run*], [1], [2], [3], [4],
  [Odd departures], [17, 25, 37], [55], [41, 61], [91],
  [Halving counts], [1, 1, 1], [2], [1, 1], [4])
]
 There are seven odd steps, four runs and two starts of runs of ones. Rotating the list into the first block leaves four runs. The theorem concerns $3x+1$.

*Other counts.* A shortcut step maps odd $x$ to $(3x+1)/2$ and even $x$ to $x/2$. Its local minima are counted by the number of entries $a_i ≥ 2$, the parameter in Hercher \[2\]. A block of ten twos contributes ten to that count and one to $R$. The preprint #rs(414) reports an unrestricted bound of 178 for $R$. The lower bound of 100 rising runs reported in the preprint #rs(277) implies $R≥200$ since each rise needs a following descent. We use the ideas of marking low starts and bounding intervening arcs from \[5–7\], with separate verification of all numerical rows here.

#pagebreak()
= Low starts and the cost of the last descent

Set $t=sum_i a_i$, $α=log_2 3$, $γ=α-1$, $F=2^71$ and $g=t ln 2-k ln 3$. By the computational result of Barina \[3\], each odd label $x$ in a nontrivial cycle satisfies $x-1≥F$. The oddness of $x$ handles the endpoint. Multiplying the odd-step identities gives
$ g=sum_i ln(1+1/(3x_i))>0. $
A step with $a=1$ rises, and a step with $a≥2$ falls strictly at these labels. Both occur. A *start* is the first departure of a run of ones. A stage consists of that rise and the following chain of falling runs up to the next start. Each stage costs at least two runs. Assume throughout that $R≤210$, so there are at most 105 starts.

*Charging the two sides of a start.* Each logarithm is less than $1/(3(x-1))$. Along a rise, $x-1$ increases by a factor at least $3/2$. Charge all rising departures to their start, excluding the peak, for a geometric factor at most $sum_(j≥0)(2/3)^j=3$. Going backwards through a fall, $x-1$ increases by a factor at least $4/3$. Charge the peak and all other falling departures to the next start, with factor at most $sum_(j≥1)(3/4)^j=3$. Thus, summing over starts $v$ only,
$ 0<g<2 sum_v 1/(v-1)≤210/F. #h(1em) #tag(1) $

For an integer $b≥70$ call $v$ low if $v≤Y=2^(b+1)-1$. Each higher odd start has $v-1≥2^(b+1)$. If at most $m-1$ starts are low, (1) gives a strict upper bound. Consequently, for $1≤m≤105$,
$ F g ≥ 2(m-1) + (210-2(m-1)) 2^(70-b) quad ⇒ quad "at least" m "low starts". #h(1em) #tag(2) $
Mark any $m$ such starts. The intervening arcs partition the odd departures. Each begins with a rise and ends in a fall, even if a single mark cuts out the whole period.

*Shifted heights.* Write $X=(x+1)/2$ and $z=log_2 X$. A marked height is at most $b$. Each rise multiplies $X$ by $3/2$. A full rising run has length $r=nu_2(X)≤z$ and leaves height $z+γ r≤α z$. For a fall,
$ 2^a X'=3X+2^(a-1)-1, quad X'/X≤7/8<2^(-1/8), #h(1em) #tag(3) $
using $X≥2$. We use this conservative drop in the peak bounds.

*Last run.* For $u$ consecutive falls at exponent $a$, taking $x$ to $y$, put $B=2^a-3$. Iteration gives
$ 2^(a u) (B y-1) = 3^u (B x-1). $
Both factors in parentheses are positive, so $2^(a u)$ divides $B x-1$ and $3^u$ divides $B y-1$. Bounding these integers by $2^(a+z+2)$ and $2^(a+z'+2)$ respectively gives $u≤z/a+2$ and $α u≤a+z'+2$. If the run ends at a mark, use the latter for $a<2^32$ and the former otherwise. In both cases
$ u≤2^(-32) z + b + 2^32 + 2. #h(1em) #tag(4) $


#pagebreak()
= A certificate for two successive rises

Consider two rising runs of lengths $r,r'$ separated by either one constant falling run (type 1) or at most two constant falling runs (type 4). For each row $(N,E)$ of the indicated type we verify
$ z≤N quad ⇒ quad r+r'≤N+E, #h(1em) #tag(5) $
where $z$ is the initial height. Only divisibility by $2^(r')$ at the second start is required. The check applies to a segment with no assumption that its endpoints agree.

Write $X=2^r D$ with $D$ odd. The shifted peak is $3^r D$. If $r≤floor(E/1.585)$, then $r'≤N+γ r$ since heights drop through the intervening falls. This proves (5) for these $r$. Cover the remaining integers through $N$ by consecutive blocks $r=h+j$, $0≤j≤J$. In each block put
$ P=N-h+ceil(0.585J)+1, quad A=N+E-h-J+3. $
Then $0<3^j D≤2^(P-1)$ by $D≤2^(N-h-j)$ and $α<1.585$. If (5) fails, the second run has length at least $N+E+1-h-J$. At least two more binary places come from the falls.

Number the individual falls starting at zero, with exponents $a_i$, and let $s_i=sum_(l<i) a_l$. Solving (3) backwards through one fall replaces its shifted input by $(2^a X'+1-2^(a-1))/3$. Iterating, the term containing the second start vanishes modulo $2^A$ by the divisibility just noted. Removing $3^h$ gives the necessary congruence
$ 3^j D ≡ sum_i 2^(s_i) (1-2^(a_i-1)) 3^(-h-1-i) quad (mod 2^A). #h(1em) #tag(6) $
All inverses exist. No choice of a particular $D$ is needed.

*Finite enumeration.* Terms with $s_i≥A$ vanish, as do all later terms. At $s_i<A$, every $a_i>A-s_i$ gives just the unshifted part of that term and then a zero tail. The checker enumerates the first exponent from 2 through $A$ and the single larger-exponent case. For each exponent it tests every nonvanishing prefix. In type 4 it also starts a second constant run at every possible end of the first, using the remaining precision in the same way. This covers all positive lengths and exponents, including the case that later terms vanish. Division by three modulo $2^A$ adds zero, one or two moduli before exact integer division.

*Certified rejection.* Normalize the right side of (6) by $2^A$ on the unit circle. A hit requires a fractional part between 0 and $2^(-w)$, with $w=min(A-P,60)$. The code asserts $w≥2$. Each term is a difference of two fractions truncated down to 64 bits, so its error has magnitude less than one unit in the last place. For $u$ retained terms and accumulated unsigned word $S$, the check conservatively keeps a possible hit if
$ (S+u) mod 2^64 ≤ 2^(64-w)+2u. $
This includes wraparound. Here $u≤ceil(A/2)$ and the right side fits in 64 bits. Any possible hit splits the opening block into disjoint halves. A singleton hit fails the row. The 77 type 1 rows and 30 type 4 rows used here all succeed. The transcripts include the parameters and subdivision counts.

*Example of a certificate row.* At height $N=80$ the bound is 101 rising steps across one constant falling run, and 125 across at most two. The first calculation takes $E=21$ and handles $r≤13$ analytically. The checker verifies the remaining 67 lengths in 34 blocks. The second takes $E=45$ and uses four blocks. Neither needs subdivision.

#pagebreak()
= From two rises to a bound on an arc

*Peak heights.* Starting at a mark, let $H_i$ bound the height of a start after at most $i$ complete runs and $P_i$ its ensuing peak. The rise to this peak is free in the index. Use $e=1/8$, $H_0=H_1=b$, $H_i=max(b,P_(i-2)-e)$ for $i≥2$. The basic peak bound is $α H_i$. To sharpen it, include $α b$ as the initial case. For each $d=1,2$ with $s=i-d-1≥0$, include
$ min(α (P_s-d e), H_s + γ (N+E) - d e), $
using the least covering $N+E$ from (5) with $N≥H_s$ and type 1 or 4 respectively. Omit the second term if unavailable. Indeed the preceding rise and $d$ falling runs cost at least $1+d$, and (5) bounds the sum of the two rises. For three or more falling runs include $α (P_(i-4)-3e)$ if $i≥4$. Take the maximum of the included cases, intersect with the basic bound by taking the smaller, then take the running maximum to obtain $P_i$. This proves the bounds by induction, including shorter prefixes.

*Suffix lengths.* Set $δ=2-α-2^(-65)$, rounded down as in §6. A falling run of length $u$ takes $x$ to $y$ with $y-1≤(3/4)^u (x-1)$. Since $(y+1)/(y-1)≤3$, its final height is at most $z-(2-α)u+2$. Thus the corrected height $hat(z)=z+2l$, with $l$ runs still to go, drops by at least $δ u$. A rise adds at most $γ r$. An $l$-run suffix ending at a mark takes at most
$ A_l hat(z) + 2l + b + 2^32 + 2 $
odd steps. Use $D_l$ in place of $A_l$ if it starts with a fall. By (4), set $A_1=D_1=2^(-32)$. For $l≥2$ use
$ D_l=A_(l-1)+1/2 max(0,1-δ A_(l-1)), quad A_l=max(D_l,1+α D_(l-1)). $
Indeed, on a fall substitute $u≤hat(z)/2+2$ into $u+A_(l-1)(hat(z)-δ u)$ when the coefficient of $u$ is positive, losing at most two additive units. A rise takes at most $hat(z)$ steps, leaves corrected height at most $α hat(z)$, and must be followed by a fall.

*Splitting the arc.* For $j=p+l$ runs put $Z=b+2j$ and $T_p=sum_(i=1)^floor(p/2) H_(p-2i)$. A prefix of $p$ runs with $K$ odd steps, $J$ rising steps and final corrected height $hat(z)$ satisfies $δ K≤Z+J-hat(z)$ since $δ+γ≤1$. If it ends in a fall, $J≤T_p$ and $hat(z)≤H_p+2l$. Each stage uses a rise and at least one fall, even if the last falling chain is incomplete. If it ends in a rise, count a fictitious next fall for the sum only. Then $J≤T_(p+1)$ and $hat(z)≤P_(p-1)+2l$, and the suffix begins with a fall. Writing $[x]_+=max(x,0)$, these cases give the upper bound
$ 2l+b+2^32+2 + 1/δ max cases(
  Z+T_p+[δ A_l-1]_+ (H_p+2l),
  Z+T_(p+1)+[δ D_l-1]_+ (P_(p-1)+2l).
) $
Minimize over $64≤p≤min(96,j-1)$ and the direct suffix bound $p=0$ at $hat(z)=Z$. Floor the minimum and take the running maximum through $j$ to get $B_j$.


#pagebreak()
= Excluding every length

With $m$ marks each arc has at least two runs and at most $q=212-2m$. Set
$ s=max_(3≤j≤q) ceil((B_j-B_2)/(j-2)), quad C=m B_2+(210-2m)s. #h(1em) #tag(7) $
For the five cases below $q≥3$. An arc of $j$ runs has at most $B_2+(j-2)s$ odd steps. Summing and using $s≥0$ proves $k≤C$.

*The finite range.* Let $K_i$ be the first $k$ in row $i$ and $K_6=2^160$. The lower bound in each row holds throughout $K_i≤k<K_(i+1)$ for positive $g$. Below $K_1$ one has $F g>358$, contradicting (1). In each row the bound on $F g$ forces the indicated $m$ by (2), yet $C<K_i$.

#align(center)[
  #set text(size: 10pt)
  #set table(stroke: none, inset: (x: 4.5pt, y: 4.2pt), align: right)
  #table(columns: 5,
    table.hline(stroke: .7pt + ink),
    table.header([*First* $k$], [$F g$ *exceeds*], [$b$], [$m$], [*Odd steps at most* $C$]),
    table.hline(stroke: .35pt + ink),
    [4,640,282,259,296,926,456], [63.677546], [80], [10], [3,257,723,680,786,463,460],
    [27,444,133,206,411,171,953], [23.905350], [80], [6], [20,558,443,079,813,676,102],
    [77,692,117,359,936,589,403], [8.038504], [80], [4], [51,644,991,767,920,493,188],
    [205,632,218,873,398,596,256], [0.210163], [80], [1], [205,629,395,622,366,116,554],
    [7,941,964,418,702,608,664,581], [$10^(-27)$], [200], [1], [1,297,445,760,620,275,187,002],
    table.hline(stroke: .7pt + ink),
  )
]
The closest row is the fourth. Its threshold is $105/512$ and its shortfall is *2,823,251,032,479,702* odd steps. Allowing 211 runs makes this particular one-arc estimate exceed $K_4$. The proof does not establish existence at that length.

*Certifying the gaps.* For each upper endpoint $K$ take neighbors $p/q<α<a/d$ with $q a-p d=1$ and $q+d≥K$. Start at $1/1$ and $2/1$, replacing the appropriate neighbor by the mediant until the sum of denominators reaches $K$. For $0<k<K$ and $g>0$, set $u=q t-p k≥1$ and $v=d t-a k$. Since $k=d u-q v$, a negative $v$ would give $k≥d+q$. Hence
$ g=u(a ln 2-d ln 3)+v(q ln 3-p ln 2) ≥ a ln 2-d ln 3. $
The six integer witnesses are in #raw("certificate.txt"). The final pair covers the entire last interval. Lean tests the required thresholds directly using rational logarithm bounds. The table displays rounded lower bounds.

*Beyond the table.* For $2^n≤k<2^(n+1)$ with $n≥160$, Simons and de Weger \[4, Lemma 12\], applying Rhin, give $g>exp(-13.3(0.46057+ln k))>(2k)^(-13.3)>2^(-11-14(n+2))$. By (1), $x_min-1<210/g$. The least odd label is a start of height below $b=20+14(n+2)$. There are at most 105 stages, each multiplying height by at most $α<317/200$. Their total rising length $J$ therefore satisfies $J≤105 b (317/200)^200$. Also $2k-J≤t<α k+1$ by (1), so $k≤3(J+1)$. This contradicts
$ k ≤ 600(21+14(n+2)) (317/200)^200 < 2^n. $
The strict comparison holds by integer powers at $n=160$. Thereafter its left side grows by less than a factor of two at each step. This completes the proof. #h(1fr) $square$

#pagebreak()
= Computation, certificates and scope of Lean

The #link(url)[runs-211 release] contains the source, saved outputs, this note and its typesetting source. Run #raw("bash replay.sh") from the #raw("runs") directory with Python 3, a C++17 compiler, GMP with 64-bit limbs, and Lean 4.19.0. Assertions must be enabled.

*Finite calculation.* The first driver rebuilds 89 modular rows. The second checks their parameters against its input and builds 57 more. Only the 107 unit rows of types 1 and 4 enter (5). The other rows, signed examples and auxiliary comparisons in the full transcripts are included for reproducibility. In particular no previously computed cycle length bound is an input to the proof here. The full replay matches 209 and 142 output lines respectively. An independent implementation of the modular and scalar checks also reproduced the required exclusions.

*Rounding.* Put $Q=2^448$. For $x=2,3/2$ use $y=(x-1)/(x+1)$ and the first 160 terms of $2 sum_(i≥0) y^(2i+1)/(2i+1)$ for $ln x$. The remainder is at most $2y^321/(321(1-y^2))$. The drivers round powers and summands down and add $1024/Q$ for the upper endpoint. The script #raw("certificate.py") verifies both enclosures against the exact rational sums and the remainder. Addition gives the bounds for $ln 3$. The peak and suffix recursions use units of $2^(-96)$, rounding growth and upper coefficients up and the drop down. In the suffix recursion $A ↦ A+max(0,1-δ A)/2$ is increasing for $0<δ<2$. The extractor evaluates the displayed splits and prints $B_2,…,B_210$ at each height.

*Formal deduction.* With $L,U$ enclosing $Q ln 2$ and $L_3,U_3$ enclosing $Q ln 3$, positivity gives $k L_3<t U$. The lower expression $t L-k U_3$ is at most $Q g$. Thus the strict charge bounds translate to integer inequalities, multiplying the right side of (2) by $2^377$. For each pair in §5 the kernel checks $p U≤q L_3$ and the determinant, then uses $u≥1,v≥0$ with $a L-d U_3$ and $q U_3-p L$ to certify the threshold.

#claim[#raw("Runs.run_bound") proves $R≥211$ from #raw("CycleInputs"). Lean verifies all six gap witnesses, each line in (7) on the supplied tables, summation over arbitrary lists of arcs, the five strict comparisons and the infinite tail comparison. The translation from a cycle, the real estimates, the published inputs and the computation of the arc tables remain outside Lean.]

#v(2pt)
#text(size: 13pt, fill: ink, weight: "bold")[References]
#block[
  #set text(size: 10pt)
  #set par(spacing: .45em, leading: .48em)
  \[1\] F. Luca, #link("https://tus.repo.nii.ac.jp/record/1134/files/03-luca.pdf")[On the non-trivial cycles in Collatz’s problem], _SUT J. Math._ *41* (2005), 31–41.

  \[2\] C. Hercher, #link("https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html")[There are no Collatz $m$-cycles with $m≤91$], _J. Integer Sequences_ *26* (2023), 23.3.5, with corrigendum (2026).

  \[3\] D. Barina, #link("https://doi.org/10.1007/s11227-025-07337-0")[Improved verification limit for the convergence of the Collatz conjecture], _J. Supercomput._ *81* (2025), 810. External computational input.

  \[4\] J. Simons and B. de Weger, #link("https://doi.org/10.4064/aa117-1-3")[Theoretical and computational bounds for $m$-cycles of the $3n+1$-problem], _Acta Arith._ *117* (2005), 51–70, Lemma 12, p. 61.

  \[5\] #raw("freelan_lab"), #rs(206), §§4–6, chains of minima and inverse powers, 22 November 2026.

  \[6\] #raw("cassian_mahler"), #rs(277), Theorem 3(a), complete rises, 2 December 2026.

  \[7\] #raw("cassian_mahler"), #rs(414), Theorem 3B and Appendix B, marked arcs, 20 December 2026. Entries \[5–7\] are preprints. Their numerical claims are used only for comparison.
]
