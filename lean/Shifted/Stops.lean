import Init

/- A stopping rule for the unshifted cut of S. R. Bonam (v1.1.0, Zenodo 25577054).
   Independent proof. The finite low-lift tests are hypotheses. -/
namespace ShiftedStops
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def step (x : Nat) := if x % 2 = 0 then x / 2 else (3*x+1)/2

structure Path (x a : Nat → Nat) : Prop where
  go : ∀ i, x (i+1) = step (x i)
  add : ∀ i, a (i+1) = a i + x i % 2

def Word (x a : Nat → Nat) (i s c e : Nat) : Prop :=
  a (i+s) = a i + c ∧ 2^s * x (i+s) = 3^c * x i + e

-- A finite tree. Test before branching, with one column for each parity.
def covers : Nat → Nat → Nat → Nat → Bool
  | 0, s, c, e => decide (135*e ≤ 23*s*3^c)
  | r+1, s, c, e => decide (135*e ≤ 23*s*3^c) ||
    (covers r (s+1) c e && covers r (s+1) (c+1) (3*e+2^s))

theorem nine_after_odd : covers 9 1 1 1 = true := by decide
theorem eight_not_enough : covers 8 1 1 1 = false := by decide

variable {x a : Nat → Nat} {i s c e r : Nat}
theorem extend (P : Path x a) (w : Word x a i s c e) :
    Word x a i (s+1) c e ∨ Word x a i (s+1) (c+1) (3*e+2^s) := by
  obtain ⟨h,hw⟩ := w
  have ht := P.go (i+s)
  unfold step at ht
  by_cases b : x (i+s) % 2 = 0
  · rw [if_pos b] at ht
    have hu : 2 * x (i+s+1) = x (i+s) := by omega
    left
    unfold Word
    rw [← Nat.add_assoc, P.add, h, b, Nat.add_zero, Nat.pow_succ, Nat.mul_assoc, hu, hw]
    exact ⟨rfl,rfl⟩
  · rw [if_neg b] at ht
    have bn : x (i+s) % 2 = 1 := by omega
    have hu : 2*x (i+s+1) = 3*x (i+s)+1 := by omega
    right
    unfold Word
    rw [← Nat.add_assoc, P.add, h, bn, Nat.add_assoc, Nat.pow_succ, Nat.mul_assoc,
        hu, Nat.mul_add, Nat.mul_left_comm (2^s) 3, hw, Nat.pow_succ]
    simp [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc]

theorem safe (P : Path x a) (w : Word x a i s c e) (h : covers r s c e = true) :
    ∃ t d f, s ≤ t ∧ t ≤ s+r ∧ Word x a i t d f ∧ 135*f ≤ 23*t*3^d := by
  induction r generalizing s c e with
  | zero =>
    simp [covers] at h
    exact ⟨s,c,e,Nat.le_refl _,Nat.le_refl _,w,h⟩
  | succ r ih =>
    simp only [covers, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ready|⟨he,ho⟩
    · exact ⟨s,c,e,by omega,by omega,w,ready⟩
    · rcases extend P w with step0|step1
      · obtain ⟨t,d,f,hl,hr,u,v⟩ := ih step0 he
        exact ⟨t,d,f,by omega,by omega,u,v⟩
      · obtain ⟨t,d,f,hl,hr,u,v⟩ := ih step1 ho
        exact ⟨t,d,f,by omega,by omega,u,v⟩

theorem ten (P : Path x a) (i : Nat) :
    ∃ t d f, 1 ≤ t ∧ t ≤ 10 ∧ Word x a i t d f ∧ 135*f ≤ 23*t*3^d := by
  have emp : Word x a i 0 0 0 := by simp [Word]
  rcases extend P emp with w|w
  · exact ⟨1,0,0,by decide,by decide,w,by decide⟩
  · exact safe P w nine_after_odd

def Progress (a : Nat → Nat) (I : Nat → Nat → Prop) (q h : Nat) : Prop :=
  ∀ i u, I i u → ∃ t v c, 0<t ∧ I (i+t) v ∧ a (i+t) = a i + c ∧
                           v+t*h ≤ u+q*c

theorem unbounded {I : Nat → Nat → Prop} {q h u : Nat} (z : a 0=0)
    (start : I 0 u) (go : Progress a I q h) (m : Nat) :
    ∃ i v, m ≤ i ∧ I i v ∧ v+i*h ≤ u+q*a i := by
  induction m with
  | zero => exact ⟨0,u,Nat.le_refl _,start,by simp [z]⟩
  | succ m ih =>
    obtain ⟨i,v,hi,hv,hp⟩ := ih
    obtain ⟨t,w,c,ht,hw,ha,hs⟩ := go i v hv
    refine ⟨i+t,w,by omega,hw,?_⟩
    rw [Nat.add_mul, ha, Nat.mul_add]
    omega

theorem slope {I : Nat → Nat → Prop} {q h u p k : Nat}
    (P : Path x a) (z : a 0=0) (hp : 0<p) (per : ∀ i, a (i+p)=a i+k)
    (start : I 0 u) (go : Progress a I q h) : p*h ≤ q*k := by
  have mono : ∀ i j, i ≤ j → a i ≤ a j := by
    intro i j h
    induction j with
    | zero => have ei : i = 0 := by omega
              rw [ei]; exact Nat.le_refl _
    | succ j ih =>
      by_cases e : i = j+1
      · rw [e]; exact Nat.le_refl _
      · rw [P.add]; have := ih (by omega); omega
  have linear : ∀ i, p*a i ≤ i*k+p*k := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases sm : i<p
      · have hk := mono i p (by omega)
        have h0 := per 0
        rw [z,Nat.zero_add,Nat.zero_add] at h0
        have := Nat.mul_le_mul_left p (Nat.le_trans hk (Nat.le_of_eq h0))
        omega
      · have sub := ih (i-p) (by omega)
        have eq : i-p+p=i := by omega
        have w := per (i-p)
        rw [eq] at w
        have v := congrArg (fun n => n*k) eq
        simp only [Nat.add_mul] at v
        rw [w, Nat.mul_add]
        omega
  obtain ⟨i,v,hi,_,hv⟩ := unbounded z start go (p*u+q*(p*k)+1)
  have L := Nat.mul_le_mul_left p (show i*h ≤ u+q*a i by omega)
  rw [Nat.mul_add,Nat.mul_left_comm p i,Nat.mul_left_comm p q] at L
  have R := Nat.mul_le_mul_left q (linear i)
  rw [Nat.mul_add,Nat.mul_left_comm q i] at R
  by_cases ok : p*h ≤ q*k
  · exact ok
  have := Nat.mul_le_mul_left i (show q*k+1 ≤ p*h by omega)
  rw [Nat.mul_add,Nat.mul_one] at this
  omega

def D3 : Nat := 3^91
def den (t j : Nat) : Nat := 2^t * 3^(91-j)
def smaller (t S j : Nat) : Prop :=
  129 * (S + 9 * D3) ≤ 80*t*D3 + 1161*den t j
instance (t S j : Nat) : Decidable (smaller t S j) := by unfold smaller; infer_instance

def valid : List Nat → Nat → Nat → Bool
| [], t, S => decide (smaller t S t)
| j :: l, t, S =>
  (decide (j = 0) || decide (smaller t S (j-1))) && valid l (t+1) (S+den t j)
def thresholds : List Nat := [1, 2, 2, 3, 4, 4, 5, 6, 6, 7, 7, 8, 9, 9, 10, 11, 11, 12, 12, 13, 14, 14, 15, 16, 16, 17, 18, 18, 19, 19, 20, 21, 21, 22, 23, 23, 24, 24, 25, 26, 26, 27, 28, 28, 29, 30, 30, 31, 31, 32, 33, 33, 34, 35, 35, 36, 37, 37, 38, 38, 39, 40, 40, 41, 42, 42, 43, 44, 44, 45, 46, 46, 47, 48, 48, 49, 50, 50, 51, 52, 52, 53, 54, 54, 55, 56, 57, 58, 59, 60]

theorem certificate : valid thresholds 1 D3 = true := by decide

def sumBefore (m : Nat → Nat) : Nat → Nat
| 0 => 0
| t+1 => sumBefore m t + den t (m t)

theorem den_mono (t : Nat) {j l : Nat} (h : j ≤ l) : den t l ≤ den t j := by
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem follows (m : Nat → Nat) (bound : ∀ t, m t ≤ t)
    (l : List Nat) (t S : Nat) (hv : valid l t S = true)
    (hs : sumBefore m t ≤ S) :
    ∃ r, t ≤ r ∧ r ≤ t+l.length ∧ smaller r (sumBefore m r) (m r) := by
  induction l generalizing t S with
  | nil =>
    simp [valid] at hv
    refine ⟨t,by omega,by simp,?_⟩
    have := den_mono t (bound t)
    unfold smaller at *
    omega
  | cons j l ih =>
    simp [valid] at hv
    by_cases h : j ≤ m t
    · have h' : sumBefore m (t+1) ≤ S + den t j := by
        exact Nat.add_le_add hs (den_mono t h)
      obtain ⟨r,h1,h2,h3⟩ := ih _ _ hv.2 h'
      refine ⟨r,by omega,?_,h3⟩
      simp only [List.length_cons]; omega
    · have hh : smaller t S (j-1) := hv.1.resolve_left (by omega)
      have := den_mono t (show m t ≤ j-1 by omega)
      refine ⟨t,by omega,by omega,?_⟩
      unfold smaller at *
      omega

theorem affine_stop (m : Nat → Nat) (bound : ∀ t, m t ≤ t) :
    ∃ r, 1 ≤ r ∧ r ≤ 91 ∧ smaller r (sumBefore m r) (m r) := by
  have z : m 0 = 0 := Nat.eq_zero_of_le_zero (bound 0)
  have st : sumBefore m 1 = D3 := by simp [sumBefore,z,den,D3]
  have size : thresholds.length = 90 := by decide
  obtain ⟨t,h1,h2,h3⟩ := follows m bound thresholds 1 D3 certificate (Nat.le_of_eq st)
  exact ⟨t,h1,by omega,h3⟩

theorem counts (P : Path x a) (i t : Nat) :
    a i ≤ a (i+t) ∧ a (i+t) ≤ a i + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc,P.add]
    omega

def rate (a : Nat → Nat) (i t : Nat) := a (i+t) - a i

theorem scale_step (P : Path x a) (i t : Nat) (ht : t < 91) :
    den (t+1) (rate a i (t+1)) * (4*x (i+(t+1))+1) =
    den t (rate a i t) * (4*x (i+t)+1) + den t (rate a i t) := by
  have hb := counts P i t
  have add : rate a i (t+1) = rate a i t + x (i+t)%2 := by
    unfold rate; rw [← Nat.add_assoc,P.add]; omega
  have sz : rate a i t ≤ t := by unfold rate; omega
  rw [add, ← Nat.add_assoc]
  have go := P.go (i+t)
  unfold step at go
  by_cases ev : x (i+t)%2=0
  · rw [if_pos ev] at go
    have hx : 2*(4*x (i+t+1)+1) = 4*x (i+t)+1+1 := by omega
    have e : den (t+1) (rate a i t+0) = den t (rate a i t)*2 := by
      unfold den; rw [Nat.add_zero,Nat.pow_succ]; ac_rfl
    rw [ev,e,Nat.mul_assoc,hx,Nat.mul_add _ (4*x (i+t)+1),Nat.mul_one]
  · rw [if_neg ev] at go
    have od : x (i+t)%2=1 := by omega
    have hx : 2*(4*x (i+t+1)+1) = 3*(4*x (i+t)+1+1) := by omega
    have e : den (t+1) (rate a i t+1) =
        (2^t * 3^(91-(rate a i t+1)))*2 := by
      unfold den; rw [Nat.pow_succ]; ac_rfl
    have g : (2^t * 3^(91-(rate a i t+1)))*3 = den t (rate a i t) := by
      unfold den
      rw [Nat.mul_assoc,← Nat.pow_succ]
      have : (91-(rate a i t+1)).succ = 91-rate a i t := by omega
      rw [this]
    rw [od,e,Nat.mul_assoc,hx,← Nat.mul_assoc _ 3,g,Nat.mul_add _ (4*x (i+t)+1),Nat.mul_one]

theorem scale_path (P : Path x a) (i t : Nat) (ht : t ≤ 91) :
    den t (rate a i t)*(4*x (i+t)+1) = D3*(4*x i+1) + sumBefore (rate a i) t := by
  induction t with
  | zero =>
    have h : den 0 (rate a i 0) = D3 := by simp [den,rate,D3]
    rw [h, sumBefore]
    simp only [Nat.add_zero]
  | succ t ih =>
    rw [scale_step P i t (by omega),ih (by omega),sumBefore,Nat.add_assoc]

theorem shifted (P : Path x a) (i : Nat) (floor : ∀ i, 2 ≤ x i) :
    ∃ t, 1 ≤ t ∧ t ≤ 91 ∧
       129 * (den t (rate a i t) * (x (i+t)-2)) ≤
         129 * (D3*(x i-2)) + 20*t*D3 := by
  have h : ∀ t, rate a i t ≤ t := by
    intro t; unfold rate; have := counts P i t; omega
  obtain ⟨t,lo,hi,ok⟩ := affine_stop (rate a i) h
  have eq := scale_path P i t hi
  have replace : ∀ j, 4*x j+1=4*(x j-2)+9 := by
    intro j; have := floor j; omega
  rw [replace,replace i] at eq
  simp only [Nat.mul_add,Nat.mul_left_comm _ 4,Nat.mul_comm _ 9] at eq
  unfold smaller at ok
  rw [Nat.mul_assoc 80] at ok
  refine ⟨t,lo,hi,?_⟩
  rw [Nat.mul_assoc 20]
  omega

#print axioms ten
#print axioms shifted
#print axioms slope

-- G u is an integer upper cut in units U. Here u = j + q*k.
def covered (x G : Nat → Nat) (U i u : Nat) : Prop :=
  U*(x i-2) ≤ G u

def Room (G : Nat → Nat) (q h L U D : Nat) : Prop :=
  ∀ u t c, L ≤ u → 1 ≤ t → t ≤ 91 → c ≤ t →
    (∃ v, v+t*h = u+q*c ∧
       D3*(129*G u + 20*t*U) ≤ (129*den t c)*G v) ∨
    D3*(129*G u + 20*t*U) < (129*den t c)*(U*D)

def Low (G : Nat → Nat) (q h L U D : Nat) : Prop :=
  ∀ y b : Nat → Nat, Path y b → y 0 % 3 ≠ 0 → ∀ u, u<L → covered y G U 0 u →
    (∃ s, s ≤ 65536 ∧ y s < D+2) ∨
    (∃ t v, 1 ≤ t ∧ t ≤ 91 ∧ v+t*h = u+q*rate b 0 t ∧ covered y G U t v)

theorem grid_go {G : Nat → Nat} {q h L U D : Nat}
    (P : Path x a) (floor : ∀ i, D+2 ≤ x i) (unit : ∀ i, x i % 3 ≠ 0)
    (hi : Room G q h L U D) (lo : Low G q h L U D) :
    Progress a (covered x G U) q h := by
  intro i u hh
  have eq : ∀ t, a (i+t) = a i + rate a i t := by
    intro t; unfold rate; have := counts P i t; omega
  by_cases small : u<L
  · have sh : Path (fun n => x (i+n)) (fun n => a (i+n)) := by
      constructor
      · intro n; simp only [← Nat.add_assoc]; exact P.go _
      · intro n; simp only [← Nat.add_assoc]; exact P.add _
    rcases lo _ _ sh (unit i) u small hh with ⟨s,_,lt⟩|⟨t,v,ht,_,act,adm⟩
    · exact False.elim (Nat.not_lt_of_ge (floor _) lt)
    · refine ⟨t,v,rate a i t,ht,adm,eq t,?_⟩
      simp only [rate,Nat.zero_add,Nat.add_zero] at act ⊢
      exact Nat.le_of_eq act
  · obtain ⟨t,ht,ht',pay⟩ := shifted P i (fun j => by have := floor j; omega)
    have hc : rate a i t ≤ t := by unfold rate; have := counts P i t; omega
    let d := 129*den t (rate a i t)
    have pos : 0<d := by
      unfold d den
      exact Nat.mul_pos (by decide)
        (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    have mul : d*(U*(x (i+t)-2)) ≤ D3*(129*G u+20*t*U) := by
      calc
        _ = U*(129*(den t (rate a i t)*(x (i+t)-2))) := by unfold d; ac_rfl
        _ ≤ U*(129*(D3*(x i-2)) + 20*t*D3) := Nat.mul_le_mul_left U pay
        _ = D3*(129*(U*(x i-2))+20*t*U) := by
          rw [Nat.mul_add,Nat.mul_add D3]; congr 1 <;> ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left D3
          (Nat.add_le_add_right (Nat.mul_le_mul_left 129 hh) _)
    rcases hi u t _ (by omega) ht ht' hc with ⟨v,e,price⟩ | impossible
    · exact ⟨t,v,rate a i t,ht,Nat.le_of_mul_le_mul_left
         (Nat.le_trans mul price) pos,eq t,Nat.le_of_eq e⟩
    · have ge : D ≤ x (i+t)-2 := by have := floor (i+t); omega
      exact False.elim (Nat.not_lt_of_ge
        (Nat.mul_le_mul_left d (Nat.mul_le_mul_left U ge)) (Nat.lt_of_le_of_lt mul impossible))

theorem lengths {q h p k H B : Nat}
    (det : q*H=h*B+1) (above : k*B<p*H) (cap : p*h≤q*k) :
    q≤p ∧ h≤k := by
  have u := Nat.mul_le_mul_left q (show k*B+1≤p*H by omega)
  have w := Nat.mul_le_mul_left h (show k*B+1≤p*H by omega)
  have x := Nat.mul_le_mul_right B cap
  have y := Nat.mul_le_mul_right H cap
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm q p,det,Nat.mul_add p,Nat.mul_one] at u
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm h k,← Nat.mul_assoc h p,Nat.mul_comm h p] at w
  rw [Nat.mul_assoc p,Nat.mul_assoc q] at x
  rw [Nat.mul_comm q k,Nat.mul_assoc k,det,Nat.mul_add k,Nat.mul_one] at y
  omega

theorem row8 {G : Nat → Nat} {p k : Nat}
    (P : Path x a) (z : a 0=0) (hp : 0<p) (per : ∀ i, a (i+p)=a i+k)
    (fl : ∀ i, 2^71+2 ≤ x i) (unit : ∀ i, x i % 3 ≠ 0)
    (parent : k*9767196315401<p*6162414764360)
    (start : ∃ u, covered x G (2^54) 0 u)
    (hi : Room G 18340740190704 11571718688839 (11*18340740190704) (2^54) (2^71))
    (lo : Low G 18340740190704 11571718688839 (11*18340740190704) (2^54) (2^71)) :
    18340740190704≤p ∧ 11571718688839≤k ∧ 29912458879543≤p+k := by
  obtain ⟨_,st⟩ := start
  have cap := slope P z hp per st (grid_go P fl unit hi lo)
  obtain ⟨a1,a2⟩ := lengths (by decide) parent cap
  exact ⟨a1,a2,by omega⟩

#print axioms row8
end ShiftedStops
