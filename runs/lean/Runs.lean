import Std

/-! Integer part of the proof for cyclic runs of equal halving counts.
The analytic and computational hypotheses are listed in CycleInputs.
All numerical tests here are by kernel reduction. -/

namespace Runs

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

-- Endpoints for 2^512 times ln 2 and ln 3, from certificate.txt.
def L : Nat := 9293584264128987901384440660653081117630633404975079641076009770578364573633075645167623918067512986930843040596952636663673675798576024949780480621393879
def U : Nat := 9293584264128987901384440660653081117630633404975079641076009770578364573633075645167623918067512986930843040596952636663673675798576024949780480621394150
def L3 : Nat := 14729982555936666726585853846463899297686186282071263049541719056933672070699316347900660925959392766230541721589965126748073733989807685330706339354428920
def U3 : Nat := 14729982555936666726585853846463899297686186282071263049541719056933672070699316347900660925959392766230541721589965126748073733989807685330706339354429191

def runFloor : Nat := 229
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

def w0 : Pair := ⟨4640282259296926456, 6724555128221608268, 4242721909926539673, 630118245525664765, 397560349370386783⟩
def w1 : Pair := ⟨27444133206411171953, 36143248623210700400, 22803850947114245497, 7354673373747273033, 4640282259296926456⟩
def w2 : Pair := ⟨77692117359936589403, 79641170620168673833, 50247984153525417450, 43497921996957973433, 27444133206411171953⟩
def w3 : Pair := ⟨205632218873398596256, 202780263237295321099, 127940101513462006853, 123139092617126647266, 77692117359936589403⟩
def w4 : Pair := ⟨7941964418702608664581, 12261796429850908150604, 7736332199829210068325, 325919355854421968365, 205632218873398596256⟩
def w5 : Pair := ⟨1461501637330902918203684832716283019655932542976, 1521591124128951857387547979364398807023542134908, 960017112983196499638536131609219136122794961297, 936021361635908802301548714003935992446832785637, 590563727034563984957508038059757509394880543411⟩
theorem first : w0.valid (price 70 1) := by decide +kernel

-- Entry u is the computed upper bound for an arc of u+2 runs.
def caps81 : List Nat := [
  4294967468, 4294967540, 4294967658, 4294967756, 4294967933, 4294968096,
  4294968388, 4294968658, 4294969139, 4294969584, 4294970376, 4294971107,
  4294972408, 4294973606, 4294975741, 4294977705, 4294981202, 4294984416,
  4294990140, 4294995393, 4295004750, 4295013329, 4295028612, 4295042608,
  4295067547, 4295090362, 4295131024, 4295168187, 4295234433, 4295294922,
  4295402769, 4295501156, 4295676606, 4295836530, 4296121769, 4296381559,
  4296844994, 4297266761, 4298019266, 4298703616, 4299924802, 4301034615,
  4303015310, 4304814174, 4308025080, 4310939374, 4316141990, 4320861147,
  4329286908, 4336925266, 4350564777, 4362922773, 4384992591, 4404978147,
  4440673917, 4472982032, 4530693218, 4582901684, 4676170252, 4760505757,
  4911183500, 5047367517, 5290704120, 5290704120, 5290704120, 5290704120,
  5290704120, 5290704120, 5290704120, 5290704120, 5290704120, 5290704120,
  5290704120, 5290704120, 5290704120, 5290704120, 5290704120, 5290704120,
  5290704120, 5290704120, 5290704120, 5290704120, 5290704120, 5290704120,
  5290704120, 5290704120, 5290704120, 5290704120, 5290704120, 5290704120,
  5290704120, 5290704120, 5290704120, 5290704120, 5290704120, 5290704120,
  5290704120, 5290704120, 5290704120, 5290704120, 5290704120, 5290704120,
  5290704120, 5290704120, 5290704120, 5290704120, 5290704120, 5290704120,
  5290704120, 5290704120, 5290704120, 5290704120, 5290704120, 5362304212,
  5627861376, 5964549230, 6383945682, 6919085444, 7582311658, 8431990254,
  9481677909, 10829888760, 12492103958, 14630469740, 17263519157, 20654250874,
  24826037759, 30201722520, 36812353185, 45334114087, 55810224799, 69318398407,
  85921156560, 107332607321, 133645882249, 167583730932, 209287827183, 263079546840,
  329177543690, 414436904334, 519198360005, 654332751602, 820374404833, 1034558850211,
  1297727421923, 1637203238225, 2054314497281, 2592372438161, 3253477343446, 4106280505094,
  5154106601406, 6505769135254, 8166534469534, 10308870401453, 12941122476461, 16336646094640,
  20508669861438, 25890448968704, 32502955722492, 41032875296813, 51513460182922, 65033064344528,
  81644414541228, 103072481664107, 129400875314362, 163363559669200, 205093119192669, 258922701821055,
  325062557684940, 410380429082542, 515209730429422, 650435358738111, 816586045573520, 1030913597081388,
  1294256483786435, 1633957617299928, 2051346660011278, 2589760219584775, 3251306902642994, 4104672205948922,
  5153200004830917, 6505752011489489, 8167631019824910, 10311375232156037, 12945393941253671, 16343148130438659,
  20517973449568322, 25903286427596885, 32520235042024832, 41055754168349220, 51543380744956882, 65071858485871382,
  81694371010183344, 103136500922875826, 129482587962827026, 163467559811538147, 205225164223945490, 259090070193718904,
  325274377701704295, 410648233770168438, 515547990879840681, 650862351291823803, 817124709485815173, 1031592896549377900,
  1295112779854609721, 1635036813949508958, 2052706391426848938, 2591473238562626128, 3253464560667429460, 4107389810010905896,
  5156622347340518653, 6510061845970394035, 8173057840978597419, 10318208693303294679, 12953997787730060432, 16353981447056234350,
  20531612764958717251, 25920459368056899552, 32541855391435552743, 41082975179486257686, 51577650741326280267, 65115005319555579171,
  81748690234230711516, 103204889599691515754, 129568684479299714363, 163575955881553657243, 205361626586429973604]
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
  5857654751, 5857654751, 5857654751, 5857654751, 5857654751, 5857654751,
  5857654751, 5857654751, 5857654751, 5857654751, 5857654751, 5857654751,
  5857654751, 5857654751, 5857654751, 5857654751, 5857654751, 5857654751,
  5857654751, 5857654751, 5857654751, 5857654751, 5857654751, 5898208641,
  6383877295, 6812443375, 7582210053, 8261471282, 9481522715, 10558126393,
  12491862343, 14198238960, 17263138213, 19967681415, 24825432251, 29112032208,
  36811385838, 43605486657, 55808674574, 66577070601, 85918667637, 102986173118,
  133641881975, 160693240658, 209281394144, 252156787235, 329167195648, 397123092217,
  519181713059, 626889270833, 820347625736, 991060081716, 1297684348182, 1568257214461,
  2054245223782, 2483093110398, 3253365952550, 3933073834513, 5153927518098, 6231239122564,
  8166246609724, 9873745263065, 12940659853823, 15646981440887, 20507926511858, 24797345140841,
  32501761512332, 39300329820924, 51511541994408, 62287018823431, 81641334005257, 98720062293691,
  129395928934583, 156465075347163, 205085178168130, 247988764145421, 325049811058769, 393050392298203,
  515189273271943, 622967654579007, 816553218791389, 987377927425414, 1294203815894814, 1564954598435901,
  2051262171100526, 2480392048345985, 3251171386460876, 3931326213037435, 5152982673802722, 6231002668786142,
  8167282527791774, 9875903953641836, 12944835206248009, 15652936345799484, 20517077750472029, 24809316903677811,
  32518799344692855, 39321838078823691, 51541079783274100, 62323642069794769, 81690683758279432, 98780642232189371,
  129476679910770499, 156563625747853909, 205215698910122626, 248147496310401693, 325259215020545627, 393304510311653749,
  515523704190606429, 623372955599399391, 817085812766670448, 988022847864773426, 1295050490912984880, 1565979306703982296,
  2052606652840023552, 2482018706136636399, 3253304873259443758, 3933906938337154317, 5156366704148755507, 6235095555451108968,
  8172648622949849872, 9882393559588000860, 12953342800098474384, 15663224662283346584, 20530564502407700327, 24825626034473316873,
  32540177876210528532, 39347689975411833932, 51574966490653059185, 62364618893719908616, 81744395457189282641, 98845591500992695979,
  129561813480747608629, 156666570446362996021, 205350634972061915098, 248310662345777395737, 325473086172006919109, 393563124916557076300,
  515862684510552268282, 623782852621779573050, 817623086445548018599, 988672521868106869931, 1295902052159054495056]

def caps (b : Nat) := if b = 81 then caps81 else caps200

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

def r1 : Band := ⟨w0.cut, w1, 81, 10, 4294967468, 15641656521021452⟩
def r2 : Band := ⟨w1.cut, w2, 81, 6, 4294967468, 95053762780850694⟩
def r3 : Band := ⟨w2.cut, w3, 81, 4, 4294967468, 234443866986505968⟩
def r4 : Band := ⟨w3.cut, w4, 81, 1, 4294967468, 908679763637765514⟩
def r5 : Band := ⟨w4.cut, w5, 200, 1, 4294967706, 5734079876790971360⟩

def Band.capacity (r : Band) := r.marks*r.base + (budgetLimit-2*r.marks)*r.slope

def Band.valid (r : Band) : Prop :=
  r.pair.valid (price r.b r.marks) ∧ (r.b = 81 ∨ r.b = 200) ∧
  1 ≤ r.marks ∧ r.marks ≤ starts ∧
  testLine r.base r.slope (caps r.b) (budgetLimit-2*r.marks) = true ∧
  r.capacity < r.start

instance (r : Band) : Decidable r.valid := by
  unfold Band.valid
  infer_instance

theorem v1 : r1.valid := by decide +kernel
theorem v2 : r2.valid := by decide +kernel
theorem v3 : r3.valid := by decide +kernel
theorem v4 : r4.valid := by decide +kernel
theorem v5 : r5.valid := by decide +kernel
theorem margin : r4.start - r4.capacity = 270592286968622624 := by decide +kernel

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
  global : R ≤ budgetLimit → t*L < k*U3 + price 70 1
  charge : R ≤ budgetLimit → ∀ b m, (b = 81 ∨ b = 200) → 1 ≤ m → m ≤ starts →
    low b < m → t*L < k*U3 + price b m
  arcs : R ≤ budgetLimit → ∀ b m, (b = 81 ∨ b = 200) → 1 ≤ m → m ≤ starts →
    m ≤ low b → ∃ xs : List Arc, xs.length = m ∧ 2*m+ex xs = R ∧
      odd xs = k ∧ ∀ x ∈ xs, IsArc b x
  large : R ≤ budgetLimit → 160 ≤ k.log2 → ∃ J : Nat,
    2*k ≤ t+J ∧ 200*t < 317*k+200 ∧
    J*200^200 ≤ starts*(20+14*(k.log2+2))*317^200

theorem passBand {k t R : Nat} {low : Nat → Nat} {r : Band}
    (ev : CycleInputs k t R low) (budget : R ≤ budgetLimit) (valid : r.valid)
    (left : r.start ≤ k) : r.pair.cut ≤ k := by
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨v, hb, h1, h2, line, short⟩ := valid
  have marks : r.marks ≤ low r.b := by
    apply Nat.le_of_not_gt
    intro few
    exact Nat.not_lt_of_le (gap v ev.positive small) (ev.charge budget _ _ hb h1 h2 few)
  obtain ⟨xs, len, runs, steps, each⟩ := ev.arcs budget _ _ hb h1 h2 marks
  have rem : ex xs ≤ budgetLimit-2*r.marks := by omega
  have bound := sumLine line xs rem each
  rw [len, steps] at bound
  have cap : k ≤ r.capacity :=
    Nat.le_trans bound (Nat.add_le_add_left (Nat.mul_le_mul_right r.slope rem) _)
  exact Nat.not_lt_of_le (Nat.le_trans left cap) short

theorem finite {k t R : Nat} {low : Nat → Nat}
    (ev : CycleInputs k t R low) (budget : R ≤ budgetLimit) : 2^160 ≤ k := by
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
#print axioms Runs.margin

end Runs
