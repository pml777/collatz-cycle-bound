import Std

/-! Integer part of the proof for cyclic runs of equal halving counts.
The analytic and computational hypotheses are listed in CycleInputs.
All numerical tests here are by kernel reduction. -/

namespace Runs

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

-- Endpoints for 2^512 times ln 2 and ln 3, as enclosed by small_rows.py.
def L : Nat := 9293584264128987901384440660653081117630633404975079641076009770578364573633075645167623918067512986930843040596952636663673675798576024949780480621393879
def U : Nat := 9293584264128987901384440660653081117630633404975079641076009770578364573633075645167623918067512986930843040596952636663673675798576024949780480621394150
def L3 : Nat := 14729982555936666726585853846463899297686186282071263049541719056933672070699316347900660925959392766230541721589965126748073733989807685330706339354428920
def U3 : Nat := 14729982555936666726585853846463899297686186282071263049541719056933672070699316347900660925959392766230541721589965126748073733989807685330706339354429191

def runFloor : Nat := 256
def budgetLimit := runFloor - 1
def starts := budgetLimit / 2

-- 2^441 times the threshold for 2^71 g. Only 70 ≤ b ≤ 200 is used.
def price (b m : Nat) : Nat :=
  (2*(m-1)*2^(b-70) + (2*starts-2*(m-1))) * 2^(511-b)

structure Pair where
  cut : Nat
  p : Nat
  q : Nat
  a : Nat
  d : Nat

def Pair.valid (w : Pair) (c : Nat) : Prop :=
  let E := w.a*L - w.d*U3
  let H := w.q*U3 - w.p*L
  0 < w.q ∧ w.p*U ≤ w.q*L3 ∧ w.q*w.a = w.p*w.d + 1 ∧
  w.cut ≤ w.q+w.d ∧ c ≤ E ∧
  E*w.q + H*w.d = L ∧ E*w.p + H*w.a = U3

instance (w : Pair) (c : Nat) : Decidable (w.valid c) := by
  unfold Pair.valid
  dsimp only
  infer_instance

/-- A single determinant-one witness bounds every eligible denominator below cut. -/
theorem gap {k t c : Nat} {w : Pair} (v : w.valid c)
    (pos : k*L3 < t*U) (small : k < w.cut) : k*U3 + c ≤ t*L := by
  let E := w.a*L - w.d*U3
  let H := w.q*U3 - w.p*L
  obtain ⟨hq, hlo, det, span, he, hl, hu⟩ := v
  have left : w.p*k + 1 ≤ w.q*t := by
    have h := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right k hlo)
      (show w.q*L3*k < w.q*t*U by
        simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
          Nat.mul_lt_mul_of_pos_left pos hq)
    rw [show w.p*U*k = U*(w.p*k) by ac_rfl, Nat.mul_comm (w.q*t)] at h
    exact Nat.lt_of_mul_lt_mul_left h
  have right : w.a*k ≤ w.d*t := by
    by_cases h : w.d*t < w.a*k
    · have h₁ := Nat.mul_le_mul_left w.d left
      have h₂ := Nat.mul_le_mul_left w.q (show w.d*t+1 ≤ w.a*k from h)
      rw [Nat.mul_add, Nat.mul_one, show w.d*(w.p*k) = w.p*w.d*k by ac_rfl,
          show w.d*(w.q*t) = w.q*(w.d*t) by ac_rfl] at h₁
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc w.q w.a k, det,
          Nat.add_mul, Nat.one_mul] at h₂
      omega
    · exact Nat.le_of_not_gt h
  have comb := Nat.add_le_add (Nat.mul_le_mul_left E left) (Nat.mul_le_mul_left H right)
  have eql : E*w.q+H*w.d = L := hl
  have equ : E*w.p+H*w.a = U3 := hu
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc,
      ← Nat.mul_assoc, Nat.add_right_comm, ← Nat.add_mul, equ, ← Nat.add_mul, eql] at comb
  rw [Nat.mul_comm k, Nat.mul_comm t]
  exact Nat.le_trans (Nat.add_le_add_left he _) comb

-- BEGIN DATA
def w93 : Pair := ⟨4640282259296926456, 6724555128221608268, 4242721909926539673, 630118245525664765, 397560349370386783⟩
def w94 : Pair := ⟨27444133206411171953, 36143248623210700400, 22803850947114245497, 7354673373747273033, 4640282259296926456⟩
def w95 : Pair := ⟨77692117359936589403, 79641170620168673833, 50247984153525417450, 43497921996957973433, 27444133206411171953⟩
def w96 : Pair := ⟨205632218873398596256, 202780263237295321099, 127940101513462006853, 123139092617126647266, 77692117359936589403⟩
def w97 : Pair := ⟨7941964418702608664581, 12261796429850908150604, 7736332199829210068325, 325919355854421968365, 205632218873398596256⟩
def w98 : Pair := ⟨15678296618531818732906, 12261796429850908150604, 7736332199829210068325, 12587715785705330118969, 7941964418702608664581⟩
def w99 : Pair := ⟨23414628818361028801231, 12261796429850908150604, 7736332199829210068325, 24849512215556238269573, 15678296618531818732906⟩
def w100 : Pair := ⟨31150961018190238869556, 12261796429850908150604, 7736332199829210068325, 37111308645407146420177, 23414628818361028801231⟩
def w101 : Pair := ⟨1752190149218482586763461, 2727782575569043909543559, 1721039188200292347893905, 49373105075258054570781, 31150961018190238869556⟩
def w102 : Pair := ⟨1461501637330902918203684832716283019655932542976, 1521591124128951857387547979364398807023542134908, 960017112983196499638536131609219136122794961297, 936021361635908802301548714003935992446832785637, 590563727034563984957508038059757509394880543411⟩

-- Height, group budget, maximum odd departures.
inductive Entry : Nat → Nat → Nat → Prop where
  | short74 : Entry 74 127 6948918414
  | short77 : Entry 77 127 7311479027
  | short81 : Entry 81 127 7311480860
  | short82 : Entry 82 127 7830812599
  | short83 : Entry 83 127 8460296074
  | short89 : Entry 89 127 9020387654
  | short93 : Entry 93 127 9026207500
  | short200 : Entry 200 127 13104466145
  | long93 : Entry 81 207 107138909029898308

-- Padding M minus the signed shift, reduction index, height and largest cap.
inductive Anchor : Nat → Nat → Nat → Nat → Prop where
  | a94 : Anchor 3 233 93 20552527630681076799
  | a95 : Anchor 8 233 93 67674166726220549340
  | a96 : Anchor 13 233 93 205570218761067250216
  | a97 : Anchor 23 233 93 2056151711560616341605
  | a98 : Anchor 23 233 93 2056151711560616341605
  | a99 : Anchor 23 233 93 2056151711560616341605
  | a100 : Anchor 23 233 93 2056151711560616341605
  | a101 : Anchor 32 224 280 17007904753956645957760
-- END DATA

def allowance := 260 * 200000 + 3000

-- At most u,v,w starts have height at most a,b,c respectively.
def ranked (a u b v c w : Nat) :=
  2*u*2^441 + 2*(v-u)*2^(511-a) + 2*(w-v)*2^(511-b) + 2*(starts-w)*2^(511-c)

structure Arc where
  groups : Nat
  steps : Nat

def groups (xs : List Arc) := (xs.map Arc.groups).sum
def odd (xs : List Arc) := (xs.map Arc.steps).sum

def ordinary (b : Nat) (x : Arc) : Prop :=
  ∀ {q z}, Entry b q z → x.groups ≤ q → x.steps ≤ z

/-- External bounds for a single arc. The last two implications use the
    two traversals only when the marks exhaust the starts through height 77. -/
structure Leader (b m n77 : Nat) (x : Arc) : Prop where
  basic : ordinary b x
  reduce : ∀ {d j h z}, Anchor d j h z → b ≤ h → x.groups ≤ j+d →
    x.steps ≤ z+allowance
  open74 : ∀ {d z}, Anchor d 233 93 z → b = 74 → m = n77 → x.groups ≤ 242+d →
    x.steps ≤ z+allowance
  open77 : ∀ {d z}, Anchor d 233 93 z → b = 77 → m = n77 → x.groups ≤ 240+d →
    x.steps ≤ z+allowance

/-- Consequences of the cycle assumptions supplied by the paper.
    The charge and arc estimates, construction of the numerical tables,
    prefix searches and the analytic input for large k are external. -/
structure CycleInputs (k t R : Nat) (low : Nat → Nat) : Prop where
  kpos : 0 < k
  positive : k*L3 < t*U
  global : R ≤ budgetLimit → t*L < k*U3 + price 70 1
  count : R ≤ budgetLimit → low 74 ≤ low 77 ∧ low 77 ≤ starts
  charge : R ≤ budgetLimit → ∀ {b m}, 70 ≤ b → b ≤ 200 → 1 ≤ m → m ≤ starts →
    low b < m → t*L < k*U3 + price b m
  sorted : R ≤ budgetLimit → ∀ {a u b v c w}, 70 ≤ a → a ≤ b → b ≤ c → c ≤ 200 →
    u ≤ v → v ≤ w → w ≤ starts → low a ≤ u → low b ≤ v → low c ≤ w →
    t*L < k*U3 + ranked a u b v c w
  arcs : R ≤ budgetLimit → ∀ {b m}, 70 ≤ b → b ≤ 200 → 1 ≤ m → m ≤ low b →
    ∃ (x : Arc) (xs : List Arc), xs.length+1 = m ∧ x.groups+groups xs = R ∧
      x.steps+odd xs = k ∧ Leader b m (low 77) x ∧
      ∀ y ∈ xs, 2 ≤ y.groups ∧ y.groups ≤ x.groups ∧ ordinary b y
  large : R ≤ budgetLimit → 160 ≤ k.log2 → ∃ J : Nat,
    2*k ≤ t+J ∧ 200*t < 317*k+200 ∧
    J*200^200 ≤ starts*(20+14*(k.log2+2))*317^200

theorem memberGroups {y : Arc} {xs : List Arc} (hy : y ∈ xs) :
    y.groups ≤ groups xs := by
  induction xs with
  | nil => simp at hy
  | cons a xs ih =>
    simp only [groups, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hy with rfl | hin
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih hin) (Nat.le_add_left _ _)

theorem restSum {xs : List Arc} {z : Nat}
    (h : ∀ y ∈ xs, 2 ≤ y.groups ∧ y.steps ≤ z) :
    2*xs.length ≤ groups xs ∧ odd xs ≤ xs.length*z := by
  induction xs with
  | nil => simp [groups, odd]
  | cons a xs ih =>
    obtain ⟨hl,hu⟩ := h a (by simp)
    obtain ⟨hl',hu'⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    change 2*(xs.length+1) ≤ a.groups + groups xs ∧ a.steps + odd xs ≤ xs.length*z+z
    omega

variable {k t R : Nat} {low : Nat → Nat}

theorem partition (ev : CycleInputs k t R low) (budget : R ≤ budgetLimit)
    {b m z : Nat} (e : Entry b starts z) (lo : 70 ≤ b) (hi : b ≤ 200)
    (pos : 1 ≤ m) (hm : m ≤ low b) :
    ∃ x : Arc, Leader b m (low 77) x ∧ x.groups+2*(m-1) ≤ budgetLimit ∧
      k ≤ x.steps+(m-1)*z := by
  obtain ⟨x,xs,hn,hg,hk,lead,others⟩ := ev.arcs budget lo hi pos hm
  have rest : ∀ y ∈ xs, 2 ≤ y.groups ∧ y.steps ≤ z := by
    intro y hy
    obtain ⟨hmin,hmax,bound⟩ := others y hy
    have := memberGroups hy
    exact ⟨hmin,bound e (by unfold starts; omega)⟩
  obtain ⟨hl,hu⟩ := restSum rest
  refine ⟨x,lead,by omega,?_⟩
  rw [show m-1=xs.length by omega]
  omega

theorem force (ev : CycleInputs k t R low) (budget : R ≤ budgetLimit)
    {w : Pair} {b m : Nat} (v : w.valid (price b m)) (h : k < w.cut)
    (lo : 70 ≤ b) (hi : b ≤ 200) (pos : 1 ≤ m) (sm : m ≤ starts) : m ≤ low b := by
  apply Nat.le_of_not_gt
  intro miss
  exact Nat.not_lt_of_le (gap v ev.positive h) (ev.charge budget lo hi pos sm miss)

theorem basicBand (ev : CycleInputs k t R low) (budget : R ≤ budgetLimit)
    {w : Pair} {b m q z l r : Nat} (long : Entry b q l) (short : Entry b starts z)
    (v : w.valid (price b m)) (lo : 70 ≤ b) (hi : b ≤ 200)
    (pos : 1 ≤ m) (sm : m ≤ starts) (cost : budgetLimit ≤ q+2*(m-1))
    (fit : l+(m-1)*z < r) (hr : r ≤ k) : w.cut ≤ k := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨x,lead,hg,hk⟩ := partition ev budget short lo hi pos
    (force ev budget v h lo hi pos sm)
  have := lead.basic long (by omega)
  omega

theorem reduceBand (ev : CycleInputs k t R low) (budget : R ≤ budgetLimit)
    {d j v p b m z r : Nat} (a : Anchor d j v p) (e : Entry b starts z)
    (lo : 70 ≤ b) (hi : b ≤ 200) (ok : b ≤ v) (pos : 1 ≤ m)
    (cost : budgetLimit ≤ j+d+2*(m-1))
    (fit : p+allowance+(m-1)*z < r) (hr : r ≤ k) : low b < m := by
  apply Nat.lt_of_not_ge
  intro hm
  obtain ⟨x,lead,hg,hk⟩ := partition ev budget e lo hi pos hm
  have := lead.reduce a ok (by omega)
  omega

theorem opening (ev : CycleInputs k t R low) (budget : R ≤ budgetLimit)
    {d p b z r : Nat} (a : Anchor d 233 93 p) (e : Entry b starts z)
    (pos : 1 ≤ low 77) (hm : low 77 ≤ low b)
    (cases : (b=74 ∧ budgetLimit ≤ 242+d+2*(low 77-1)) ∨
             (b=77 ∧ budgetLimit ≤ 240+d+2*(low 77-1)))
    (fit : p+allowance+(starts-1)*z < r) (hr : r ≤ k) : False := by
  obtain ⟨x,lead,hg,hk⟩ := partition ev budget e (by omega) (by omega) pos hm
  have bound : x.steps ≤ p+allowance := by
    rcases cases with h|h
    · exact lead.open74 a h.1 rfl (by omega)
    · exact lead.open77 a h.1 rfl (by omega)
  have := Nat.mul_le_mul_right z (Nat.sub_le_sub_right (ev.count budget).2 1)
  omega

theorem band94 (ev : CycleInputs k t R low) (budget : R ≤ budgetLimit)
    (hr : w94.cut ≤ k) : w95.cut ≤ k := by
  apply Nat.le_of_not_gt
  intro h
  have need : 12 ≤ low 81 :=
    force ev budget (w := w95) (by decide +kernel) h (by decide) (by decide)
      (by decide) (by decide)
  have haveLess : low 81 < 12 :=
    reduceBand ev budget .a94 .short81 (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hr
  exact Nat.not_lt_of_le need haveLess

theorem band95 (ev : CycleInputs k t R low) (budget : R ≤ budgetLimit)
    (hr : w95.cut ≤ k) : w96.cut ≤ k := by
  apply Nat.le_of_not_gt
  intro h
  have cap : low 93 < 8 :=
    reduceBand ev budget .a95 .short93 (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hr
  have need : 4 ≤ low 74 := by
    apply Nat.le_of_not_gt
    intro miss
    have v : w96.valid (ranked 74 3 93 7 93 7) := by decide +kernel
    apply Nat.not_lt_of_le (gap v ev.positive h)
    exact ev.sorted budget (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  have := (ev.count budget).1
  by_cases many : 5 ≤ low 77
  · exact opening ev budget .a95 .short77 (by omega) (by omega)
      (Or.inr ⟨rfl,by unfold budgetLimit runFloor; omega⟩) (by decide +kernel) hr
  · exact opening ev budget .a95 .short74 (by omega) (by omega)
      (Or.inl ⟨rfl,by unfold budgetLimit runFloor; omega⟩) (by decide +kernel) hr

theorem band96 (ev : CycleInputs k t R low) (budget : R ≤ budgetLimit)
    (hr : w96.cut ≤ k) : w97.cut ≤ k := by
  apply Nat.le_of_not_gt
  intro h
  have cap : low 93 < 6 :=
    reduceBand ev budget .a96 .short93 (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hr
  by_cases many : 2 ≤ low 77
  · exact opening ev budget .a96 .short77 (by omega) (by omega)
      (Or.inr ⟨rfl,by unfold budgetLimit runFloor; omega⟩) (by decide +kernel) hr
  have need : 1 ≤ low 74 := by
    apply Nat.le_of_not_gt
    intro miss
    have v : w97.valid (ranked 74 0 77 1 93 5) := by decide +kernel
    apply Nat.not_lt_of_le (gap v ev.positive h)
    exact ev.sorted budget (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  have := (ev.count budget).1
  exact opening ev budget .a96 .short74 (by omega) (by omega)
    (Or.inl ⟨rfl,by unfold budgetLimit runFloor; omega⟩) (by decide +kernel) hr

/-- The later intervals need one mark. At interval 101 the
    required starting height is covered by entry 224. -/
theorem oneMark (ev : CycleInputs k t R low) (budget : R ≤ budgetLimit)
    {w : Pair} {d j h p b z r : Nat} (a : Anchor d j h p) (e : Entry b starts z)
    (v : w.valid (price b 1)) (lo : 70 ≤ b) (hi : b ≤ 200) (ok : b ≤ h)
    (cost : budgetLimit ≤ j+d) (fit : p+allowance < r) (hr : r ≤ k) :
    w.cut ≤ k := by
  apply Nat.le_of_not_gt
  intro small
  have need := force ev budget v small lo hi (by decide) (by decide)
  have miss : low b < 1 :=
    reduceBand ev budget a e lo hi ok (by decide) (by omega)
      (by simpa using fit) hr
  exact Nat.not_lt_of_le need miss

theorem finite (ev : CycleInputs k t R low) (budget : R ≤ budgetLimit) :
    2^160 ≤ k := by
  have h93 : w93.cut ≤ k := by
    apply Nat.le_of_not_gt
    intro h
    have v : w93.valid (price 70 1) := by decide +kernel
    exact Nat.not_lt_of_le (gap v ev.positive h) (ev.global budget)
  have h94 : w94.cut ≤ k :=
    basicBand ev budget (m := 25) .long93 .short81 (by decide +kernel)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h93
  have h95 := band94 ev budget h94
  have h96 := band95 ev budget h95
  have h97 := band96 ev budget h96
  have h98 : w98.cut ≤ k :=
    oneMark ev budget .a97 .short81 (by decide +kernel)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h97
  have h99 : w99.cut ≤ k :=
    oneMark ev budget .a98 .short82 (by decide +kernel)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h98
  have h100 : w100.cut ≤ k :=
    oneMark ev budget .a99 .short83 (by decide +kernel)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h99
  have h101 : w101.cut ≤ k :=
    oneMark ev budget .a100 .short89 (by decide +kernel)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h100
  have h102 : w102.cut ≤ k :=
    oneMark ev budget .a101 .short200 (by decide +kernel)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h101
  exact h102

def tailFactor (n : Nat) := 600*(21+14*(n+2))

theorem doubling (n : Nat) (h : 160 ≤ n) :
    tailFactor n * 317^200 < 2^n * 200^200 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    let n := 160+i
    change tailFactor (n+1)*317^200 < 2^(n+1)*200^200
    have step : tailFactor (n+1) ≤ tailFactor n * 2 := by unfold tailFactor; omega
    calc
      _ ≤ tailFactor n * 2 * 317^200 := Nat.mul_le_mul_right _ step
      _ = 2 * (tailFactor n * 317^200) := by ac_rfl
      _ < 2 * (2^n * 200^200) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2^(n+1) * 200^200 := by rw [Nat.pow_succ 2 n]; ac_rfl

theorem tail {k t R : Nat} {low : Nat → Nat}
    (ev : CycleInputs k t R low) (budget : R ≤ budgetLimit) : k < 2^160 := by
  have lt : k < 2^(k.log2 + 1) := Nat.lt_log2_self
  by_cases hn : k.log2 < 160
  · exact Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) hn)
  have hn' : 160 ≤ k.log2 := by omega
  have lowk := Nat.log2_self_le (Nat.ne_of_gt ev.kpos)
  obtain ⟨J, rises, upper, heights⟩ := ev.large budget hn'
  have kJ : k ≤ 3*(J+1) := by omega
  have growth : (200:Nat)^200 ≤ 317^200 := by decide +kernel
  have bound : 3*(starts*(20+14*(k.log2+2))+1) ≤ tailFactor k.log2 := by
    unfold tailFactor starts budgetLimit runFloor
    omega
  have absurd : k*200^200 < k*200^200 := by
    calc
      _ ≤ 3*(J+1)*200^200 := Nat.mul_le_mul_right _ kJ
      _ = 3*(J*200^200 + 200^200) := by rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
      _ ≤ 3*(starts*(20+14*(k.log2+2))*317^200 + 317^200) :=
        Nat.mul_le_mul_left 3 (Nat.add_le_add heights growth)
      _ = 3*(starts*(20+14*(k.log2+2))+1)*317^200 := by
        rw [Nat.mul_assoc 3 (_ + 1), Nat.add_mul _ 1 (317^200), Nat.one_mul]
      _ ≤ tailFactor k.log2 * 317^200 := Nat.mul_le_mul_right _ bound
      _ < 2^k.log2 * 200^200 := doubling _ hn'
      _ ≤ k*200^200 := Nat.mul_le_mul_right _ lowk
  exact (Nat.lt_irrefl _ absurd).elim

theorem run_bound {k t R : Nat} {low : Nat → Nat}
    (ev : CycleInputs k t R low) : runFloor ≤ R := by
  apply Nat.le_of_not_gt
  intro h
  have budget : R ≤ budgetLimit := by unfold budgetLimit runFloor; unfold runFloor at h; omega
  exact Nat.not_lt_of_le (finite ev budget) (tail ev budget)

#print axioms Runs.run_bound

end Runs
