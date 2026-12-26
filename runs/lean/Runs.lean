import Std

/-! Integer part of the proof for cyclic runs of equal halving counts.
The analytic and computational hypotheses are listed in CycleInputs.
All numerical tests here are by kernel reduction. -/

namespace Runs

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

-- Endpoints for 2^448 times ln 2 and ln 3, from certificate.txt.
def L : Nat := 503806212467287336944962318911413164331589999686332526750892113008874715004345470044877937781258350830018788825857087812047298226561277
def U : Nat := 503806212467287336944962318911413164331589999686332526750892113008874715004345470044877937781258350830018788825857087812047298226562301
def L3 : Nat := 798513954391005870158209861527776144301908128391454967477285643381134612824995340274277743381327015940841140828065931550056908197444648
def U3 : Nat := 798513954391005870158209861527776144301908128391454967477285643381134612824995340274277743381327015940841140828065931550056908197446696

-- 2^377 times the threshold for 2^71 g. Only 70 ≤ b ≤ 200 is used.
def price (b m : Nat) : Nat :=
  (2*(m-1)*2^(b-70) + (210-2*(m-1))) * 2^(447-b)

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

def w0 : Pair := ⟨4640282259296926456, 6724555128221608268, 4242721909926539673, 630118245525664765, 397560349370386783⟩
def w1 : Pair := ⟨27444133206411171953, 36143248623210700400, 22803850947114245497, 7354673373747273033, 4640282259296926456⟩
def w2 : Pair := ⟨77692117359936589403, 79641170620168673833, 50247984153525417450, 43497921996957973433, 27444133206411171953⟩
def w3 : Pair := ⟨205632218873398596256, 202780263237295321099, 127940101513462006853, 123139092617126647266, 77692117359936589403⟩
def w4 : Pair := ⟨7941964418702608664581, 12261796429850908150604, 7736332199829210068325, 325919355854421968365, 205632218873398596256⟩
def w5 : Pair := ⟨1461501637330902918203684832716283019655932542976, 1521591124128951857387547979364398807023542134908, 960017112983196499638536131609219136122794961297, 936021361635908802301548714003935992446832785637, 590563727034563984957508038059757509394880543411⟩
theorem first : w0.valid (price 70 1) := by decide +kernel

-- Entry u is the computed upper bound for an arc of u+2 runs.
def caps80 : List Nat := [
  4294967466, 4294967538, 4294967654, 4294967751, 4294967926, 4294968088,
  4294968377, 4294968644, 4294969121, 4294969562, 4294970346, 4294971071,
  4294972361, 4294973550, 4294975666, 4294977615, 4294981083, 4294984272,
  4294989951, 4294995165, 4295004451, 4295012966, 4295028136, 4295042033,
  4295066793, 4295089450, 4295129829, 4295166742, 4295232539, 4295292631,
  4295399766, 4295497524, 4295671845, 4295830774, 4296114223, 4296372435,
  4296833034, 4297252299, 4298000310, 4298680694, 4299894757, 4300998284,
  4302967689, 4304756590, 4307949602, 4310848105, 4316022359, 4320716488,
  4329097297, 4336695987, 4350264250, 4362559374, 4384516267, 4404402174,
  4439918960, 4472069136, 4529496640, 4581454777, 4674273720, 4758212464,
  4908177567, 5043732733, 5285939829, 5285939829, 5285939829, 5285939829,
  5285939829, 5285939829, 5285939829, 5285939829, 5285939829, 5285939829,
  5285939829, 5285939829, 5285939829, 5285939829, 5285939829, 5285939829,
  5285939829, 5285939829, 5285939829, 5285939829, 5285939829, 5285939829,
  5285939829, 5285939829, 5285939829, 5285939829, 5285939829, 5285939829,
  5285939829, 5285939829, 5285939829, 5285939829, 5285939829, 5356118367,
  5591944847, 5975403635, 6349038275, 6956947555, 7549002997, 8512657902,
  9450902110, 10978400483, 12465340913, 14886510040, 17243113423, 21080717182,
  24815703760, 30898303296, 36817975590, 46458809248, 55841126543, 71121627852,
  85992107729, 110211270782, 133780282715, 172166889438, 209522748751, 270364222422,
  329571718244, 426003313987, 519844834908, 672685439531, 821420592516, 1063667360917,
  1299406863887, 1683359049208, 2056997186901, 2665547144190, 3257749450928, 4222278454533,
  5160896779727, 6689639222784, 8177313957208, 10600313544200, 12958222114404, 16798585740536,
  20535782333258, 26622614811295, 32545931238528, 42193332605874, 51581567058070, 66872336596204,
  81752336289350, 105987632755948, 129571874582505, 167983910817409, 205364050282148, 266245687432298,
  325491807728680, 421986919735666, 515889800343650, 668830934519095, 817663481650777, 1060069444278106,
  1295963454664754, 1680167815521770, 2054050983021284, 2663000487734679, 3255591298878501, 4220753428823438,
  5159987660285574, 6689733443505945, 8178384507629878, 10602974209811966, 12962430367351288, 16805314125086059,
  20544963727089743, 26635790377871245, 32562994874244053, 42216726714267252, 51611123751708440, 66911926710304544,
  81801694011497262, 106052892931936894, 129652616192604252, 168089857079171940, 205494534178235993, 266416119614773271,
  325701131283492105, 422259559685025284, 516224081802265229, 669265569947405454, 818195816702925450, 1060760836467675564,
  1296809697238696014, 1681266157552652515, 2055394757250575962, 2664743830008329881, 3257723642131756233, 4223519072302145116,
  5163369855882635188, 6694119396070701008, 8183747672341682335, 10609928291536060585, 12970933293854170166, 16816338595253836539,
  20558443058338838765, 26653266261131786767, 32584361620477469752, 42244427845429648514, 51644991755035590685, 66955834476067916273,
  81855376038713646466, 106122487605989494167, 129737702704964766957, 168200164539913731718, 205629395622366116383]
def caps200 : List Nat := [
  4294967706, 4294967873, 4294968140, 4294968357, 4294968746, 4294969097,
  4294969726, 4294970294, 4294971309, 4294972226, 4294973865, 4294975343,
  4294977986, 4294980370, 4294984633, 4294988475, 4294995345, 4295001535,
  4295012604, 4295022575, 4295040405, 4295056460, 4295085173, 4295111019,
  4295157243, 4295198841, 4295273239, 4295340172, 4295459888, 4295567561,
  4295760156, 4295933327, 4296243100, 4296521555, 4297019691, 4297467347,
  4298268216, 4298987744, 4300275069, 4301431358, 4303500215, 4305358033,
  4308682254, 4311666679, 4317007024, 4321800387, 4330378082, 4338075493,
  4351850630, 4364209409, 4386327479, 4406167166, 4441675183, 4473518938,
  4530513749, 4581616666, 4673086033, 4755083553, 4901857574, 5033407612,
  5268889491, 5479906773, 5857654751, 5857654751, 5857654751, 5857654751,
  5857654751, 5857654751, 5857654751, 5857654751, 5857654751, 5857654751,
  5857654751, 5857654751, 5857654751, 5857654751, 5857654751, 5857654751,
  5857654751, 5857654751, 5857654751, 5857654751, 5857654751, 5857654751,
  5857654751, 5857654751, 5857654751, 5857654751, 5857654751, 5974041734,
  6348686410, 6954796268, 7548452837, 8509255420, 9450037628, 10973014880,
  12463978207, 14877981228, 17240960999, 21067206450, 24812299621, 30876896376,
  36812587443, 46424887072, 55832593667, 71067869316, 85978590342, 110126072125,
  133758864691, 172031858994, 209488807921, 270150209872, 329517928301, 425664116824,
  519759583378, 672147827966, 821285473197, 1062815267610, 1299192702260, 1682008510401,
  2056657740263, 2663406582042, 3257211422873, 4218885725639, 5160043992713, 6684261841695,
  8175962265495, 10591790540252, 12956079640126, 16785077004989, 20532386439103, 26601203818961,
  32540548627100, 42159396739090, 51573035425640, 66818549124468, 81738813341154, 105902380999218,
  129550440212632, 167848788975493, 205330076013827, 266031522783692, 325437957253639, 421647474264588,
  515804445339734, 668292922155772, 817528190793839, 1059216708480537, 1295749013618922, 1678816251148411,
  2053711085975225, 2660858292855500, 3255052549395350, 4217358104859366, 5159133722277541, 6684351942064840,
  8177030984062576, 10594444667983314, 12960284982054349, 16791795019940095, 20541563211443587, 26614362942770381,
  32557604930227945, 42182764778911618, 51602580489606419, 66858097913358149, 81788152622757954, 105967575668643856,
  129631152586966370, 167954631403909635, 205460513563741987, 266201790385919830, 325647207342305468, 421919853351521657,
  516138610347089265, 668727144117040383, 818060341263387289, 1059907445328924793, 1296594963622193984, 1679913554474219195,
  2055054396472922736, 2662599988802799506, 3257184157627209517, 4220121138948628278, 5162514752859286558, 6688733758811504888,
  8182392302219362505, 10601392194541688811, 12968784981762833580, 16802809100342376604, 20555037903720531713, 26631822358529732058,
  32578964323690107393, 42210439809528086457, 51636436838794915963, 66901964310463333129, 81841816178174986408, 106037104774498210741,
  129716209821545840937, 168064834940844512507, 205595328602626753732, 266376461370928663717, 325860886635248311039, 422196702824360857845,
  516477286525545295440, 669165942661654900939, 818597132818379959282, 1060602927079621089289, 1297445760620275186872]

def caps (b : Nat) := if b = 80 then caps80 else caps200

def testLine (base slope : Nat) : List Nat → Nat → Bool
  | [], _ => false
  | z :: _, 0 => decide (z ≤ base)
  | z :: zs, n+1 => decide (z ≤ base) && testLine (base+slope) slope zs n

theorem onLine {xs : List Nat} {n i z base slope : Nat}
    (h : testLine base slope xs n = true) (hi : i ≤ n) (hz : xs[i]? = some z) :
    z ≤ base + i*slope := by
  induction n generalizing xs base i with
  | zero =>
    have : i = 0 := by omega
    subst i
    cases xs with
    | nil => simp at hz
    | cons a xs =>
      simp at hz
      subst a
      simpa [testLine] using h
  | succ n ih =>
    cases xs with
    | nil => simp at hz
    | cons a xs =>
      simp only [testLine, Bool.and_eq_true, decide_eq_true_eq] at h
      cases i with
      | zero =>
        simp at hz
        subst a
        simpa using h.1
      | succ i =>
        simp at hz
        have := ih h.2 (Nat.le_of_succ_le_succ hi) hz
        rw [Nat.succ_mul]
        omega

structure Band where
  start : Nat
  pair : Pair
  b : Nat
  marks : Nat
  base : Nat
  slope : Nat

def r1 : Band := ⟨w0.cut, w1, 80, 10, 4294967466, 17145913883351520⟩
def r2 : Band := ⟨w1.cut, w2, 80, 6, 4294967466, 103830520474969047⟩
def r3 : Band := ⟨w2.cut, w3, 80, 4, 4294967466, 255668275993765462⟩
def r4 : Band := ⟨w3.cut, w4, 80, 1, 4294967466, 988602863548418986⟩
def r5 : Band := ⟨w4.cut, w5, 200, 1, 4294967706, 6237720002961443362⟩

def Band.capacity (r : Band) := r.marks*r.base + (210-2*r.marks)*r.slope

def Band.valid (r : Band) : Prop :=
  r.pair.valid (price r.b r.marks) ∧ (r.b = 80 ∨ r.b = 200) ∧
  1 ≤ r.marks ∧ r.marks ≤ 105 ∧
  testLine r.base r.slope (caps r.b) (210-2*r.marks) = true ∧
  r.capacity < r.start

instance (r : Band) : Decidable r.valid := by
  unfold Band.valid
  infer_instance

theorem v1 : r1.valid := by decide +kernel
theorem v2 : r2.valid := by decide +kernel
theorem v3 : r3.valid := by decide +kernel
theorem v4 : r4.valid := by decide +kernel
theorem v5 : r5.valid := by decide +kernel
theorem margin : r4.start - r4.capacity = 2823251032479702 := by decide +kernel

-- An arc records its number of runs beyond two and its number of odd steps.
structure Arc where
  extra : Nat
  steps : Nat

def ex (xs : List Arc) : Nat := (xs.map Arc.extra).sum
def odd (xs : List Arc) : Nat := (xs.map Arc.steps).sum

def IsArc (b : Nat) (x : Arc) : Prop :=
  ∃ z, (caps b)[x.extra]? = some z ∧ x.steps ≤ z

theorem sumLine {b limit base slope : Nat}
    (line : testLine base slope (caps b) limit = true)
    (xs : List Arc) (budget : ex xs ≤ limit) (each : ∀ x ∈ xs, IsArc b x) :
    odd xs ≤ xs.length*base + ex xs*slope := by
  induction xs with
  | nil => simp [odd, ex]
  | cons x xs ih =>
    have h : ex (x::xs) = x.extra + ex xs := by simp [ex]
    rw [h] at budget
    obtain ⟨z, iz, sz⟩ := each x (by simp)
    have one := Nat.le_trans sz (onLine line (by omega) iz)
    have rest := ih (by omega) (fun y hy => each y (by simp [hy]))
    rw [show odd (x::xs) = x.steps + odd xs by simp [odd], h, List.length_cons,
      Nat.succ_mul, Nat.add_mul]
    omega

/-- External consequences of the cycle assumptions. The two tables are
    used only as bounds for individual arcs. No gap search, summed arc
    bound or exclusion of an interval is assumed. -/
structure CycleInputs (k t R : Nat) (low : Nat → Nat) : Prop where
  kpos : 0 < k
  positive : k*L3 < t*U
  global : R ≤ 210 → t*L < k*U3 + price 70 1
  charge : R ≤ 210 → ∀ b m, (b = 80 ∨ b = 200) → 1 ≤ m → m ≤ 105 →
    low b < m → t*L < k*U3 + price b m
  arcs : R ≤ 210 → ∀ b m, (b = 80 ∨ b = 200) → 1 ≤ m → m ≤ 105 →
    m ≤ low b → ∃ xs : List Arc, xs.length = m ∧ 2*m+ex xs = R ∧
      odd xs = k ∧ ∀ x ∈ xs, IsArc b x
  large : R ≤ 210 → 160 ≤ k.log2 → ∃ J : Nat,
    2*k ≤ t+J ∧ 200*t < 317*k+200 ∧
    J*200^200 ≤ 105*(20+14*(k.log2+2))*317^200

theorem passBand {k t R : Nat} {low : Nat → Nat} {r : Band}
    (ev : CycleInputs k t R low) (budget : R ≤ 210) (valid : r.valid)
    (left : r.start ≤ k) : r.pair.cut ≤ k := by
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨v, hb, h1, h2, line, short⟩ := valid
  have marks : r.marks ≤ low r.b := by
    apply Nat.le_of_not_gt
    intro few
    exact Nat.not_lt_of_le (gap v ev.positive small) (ev.charge budget _ _ hb h1 h2 few)
  obtain ⟨xs, len, runs, steps, each⟩ := ev.arcs budget _ _ hb h1 h2 marks
  have rem : ex xs ≤ 210-2*r.marks := by omega
  have bound := sumLine line xs rem each
  rw [len, steps] at bound
  have cap : k ≤ r.capacity :=
    Nat.le_trans bound (Nat.add_le_add_left (Nat.mul_le_mul_right r.slope rem) _)
  exact Nat.not_lt_of_le (Nat.le_trans left cap) short

theorem finite {k t R : Nat} {low : Nat → Nat}
    (ev : CycleInputs k t R low) (budget : R ≤ 210) : 2^160 ≤ k := by
  have h : w0.cut ≤ k := by
    apply Nat.le_of_not_gt
    intro h
    exact Nat.not_lt_of_le (gap first ev.positive h) (ev.global budget)
  have h1 := passBand ev budget v1 h
  have h2 := passBand ev budget v2 h1
  have h3 := passBand ev budget v3 h2
  have h4 := passBand ev budget v4 h3
  exact passBand ev budget v5 h4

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
    (ev : CycleInputs k t R low) (budget : R ≤ 210) : k < 2^160 := by
  have lt : k < 2^(k.log2 + 1) := Nat.lt_log2_self
  by_cases hn : k.log2 < 160
  · exact Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) hn)
  have hn' : 160 ≤ k.log2 := by omega
  have lowk := Nat.log2_self_le (Nat.ne_of_gt ev.kpos)
  obtain ⟨J, rises, upper, heights⟩ := ev.large budget hn'
  have kJ : k ≤ 3*(J+1) := by omega
  have growth : (200:Nat)^200 ≤ 317^200 := by decide +kernel
  have bound : 3*(105*(20+14*(k.log2+2))+1) ≤ tailFactor k.log2 := by
    unfold tailFactor
    omega
  have absurd : k*200^200 < k*200^200 := by
    calc
      _ ≤ 3*(J+1)*200^200 := Nat.mul_le_mul_right _ kJ
      _ = 3*(J*200^200 + 200^200) := by rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
      _ ≤ 3*(105*(20+14*(k.log2+2))*317^200 + 317^200) :=
        Nat.mul_le_mul_left 3 (Nat.add_le_add heights growth)
      _ = 3*(105*(20+14*(k.log2+2))+1)*317^200 := by
        rw [Nat.mul_assoc 3 (_ + 1), Nat.add_mul _ 1 (317^200), Nat.one_mul]
      _ ≤ tailFactor k.log2 * 317^200 := Nat.mul_le_mul_right _ bound
      _ < 2^k.log2 * 200^200 := doubling _ hn'
      _ ≤ k*200^200 := Nat.mul_le_mul_right _ lowk
  exact (Nat.lt_irrefl _ absurd).elim

theorem run_bound {k t R : Nat} {low : Nat → Nat}
    (ev : CycleInputs k t R low) : 211 ≤ R := by
  apply Nat.le_of_not_gt
  intro h
  have budget : R ≤ 210 := by omega
  exact Nat.not_lt_of_le (finite ev budget) (tail ev budget)

#print axioms Runs.run_bound
#print axioms Runs.margin

end Runs
