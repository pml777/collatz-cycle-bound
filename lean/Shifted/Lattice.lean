import Joined.Transfer

/-! P. Levchenko's grid, extending S. R. Bonam's variable
step on the unshifted cut. No outside code. The native hypotheses are explicit. -/
namespace Collatz.Composite.Ten
open Function
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def test : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | n+1, i, p, a, b =>
    (decide (135*b ≤ 23*(i+1)*a) || test n (i+1) (2*p) a b) &&
    (decide (135*(3*b+p) ≤ 23*(i+1)*(3*a)) || test n (i+1) (2*p) (3*a) (3*b+p))

theorem ten : test 10 0 1 1 0 = true := by decide +kernel
theorem nine : test 9 0 1 1 0 = false := by decide +kernel

variable {i n x t b D U q h K L z : ℕ} {G : ℕ → ℕ}

def Wins (x r : ℕ) := ∃ s e : ℕ, 0 < s ∧ s ≤ r ∧
  2^s*T^[s] x = 3^(odds s x)*x + e ∧ 135*e ≤ 23*s*3^(odds s x)

theorem sound (run : 2^i*T^[i] x = 3^(odds i x)*x+b)
    (ok : test n i (2^i) (3^(odds i x)) b = true) : Wins x (i+n) := by
  induction n generalizing i b with
  | zero => simp [test] at ok
  | succ n ih =>
    rw [test, Bool.and_eq_true] at ok
    have grow : odds (i+1) x = odds i x + T^[i] x % 2 := by
      rw [odds_cat]; simp [odds]
    by_cases v : T^[i] x % 2 = 0
    · have a : 3^(odds (i+1) x) = 3^(odds i x) := by rw [grow,v,Nat.add_zero]
      have r : 2^(i+1)*T^[i+1] x = 3^(odds (i+1) x)*x+b := by
        have d : 2*T (T^[i] x) = T^[i] x := by rw [T]; split <;> omega
        rw [iterate_succ_apply',pow_succ,mul_assoc,d,a,run]
      rcases Bool.or_eq_true _ _ |>.mp ok.1 with hj | hj
      · exact ⟨i+1,b,by omega,by omega,r,by rw [a]; exact of_decide_eq_true hj⟩
      · rw [← Nat.add_assoc, Nat.add_right_comm i n 1]
        exact ih r (by rw [a,pow_succ']; exact hj)
    · have u : T^[i] x % 2 = 1 := by omega
      have a : 3^(odds (i+1) x) = 3*3^(odds i x) := by rw [grow,u,pow_succ']
      have r : 2^(i+1)*T^[i+1] x = 3^(odds (i+1) x)*x+(3*b+2^i) := by
        have d : 2*T (T^[i] x) = 3*T^[i] x+1 := by rw [T]; split <;> omega
        rw [iterate_succ_apply',pow_succ,mul_assoc,d,a]
        linear_combination 3*run
      rcases Bool.or_eq_true _ _ |>.mp ok.2 with hj | hj
      · exact ⟨i+1,3*b+2^i,by omega,by omega,r,by rw [a]; exact of_decide_eq_true hj⟩
      · rw [← Nat.add_assoc, Nat.add_right_comm i n 1]
        exact ih r (by rw [a,pow_succ' 2]; exact hj)

theorem unshifted (x : ℕ) : Wins x 10 :=
  sound (i:=0) (b:=0) (n:=10) (by simp [odds]) ten

def target (D U q h : ℕ) (G : ℕ → ℕ) (z s c : ℕ) :=
  if s*h ≤ z+q*c then G (z+q*c-s*h) else U*D-1

def Moves (D U q h : ℕ) (G : ℕ → ℕ) (z x : ℕ) :=
  ∃ s : ℕ, 0 < s ∧ s ≤ 10 ∧ U*T^[s] x ≤ target D U q h G z s (odds s x)

structure Certificate (D U q h K L : ℕ) (G : ℕ → ℕ) : Prop where
  scale : 0 < U
  floor : 0 < D
  total : ∀ x, ∃ z, U*x ≤ G z
  edge : ∀ z c, c ≤ 1 → 3^c*G z ≤ 2*target D U q h G z 1 c
  upper : ∀ z s c, q*K ≤ z → 0 < s → s ≤ 10 → c ≤ s →
    3^c*(135*G z+23*s*U) ≤ 135*2^s*target D U q h G z s c
  sweep : ∀ z x, z < q*K → x = G z / U → x % 2 = 1 → x % 3 ≠ 0 →
    High D L x → Moves D U q h G z x


theorem usable (f : Certificate D U q h K L G) (a : U*x ≤ G z) (cx : Clear D x) :
    Moves D U q h G z x := by
  by_cases k : q*K ≤ z
  · obtain ⟨s,e,p,r,eq,win⟩ := unshifted x
    refine ⟨s,p,r,?_⟩
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 135*2^s by positivity)
    calc
      _ = 135*U*(2^s*T^[s] x) := by ring
      _ = 135*U*(3^(odds s x)*x+e) := by rw [eq]
      _ = 3^(odds s x)*(135*(U*x))+135*e*U := by ring
      _ ≤ 3^(odds s x)*(135*G z)+(23*s*3^(odds s x))*U :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a))
          (Nat.mul_le_mul_right _ win)
      _ = 3^(odds s x)*(135*G z+23*s*U) := by ring
      _ ≤ _ := f.upper z s _ k p r (odds_le s x)
  by_cases v : x%2 = 0
  · refine ⟨1,by decide,by decide,?_⟩
    have d : 2*T x = x := by rw [T]; split <;> omega
    have g := f.edge z 0 (by decide)
    simp only [iterate_one, odds, v, Nat.add_zero, pow_zero,one_mul] at g ⊢
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [mul_left_comm,d]
    exact a.trans g
  have b1 : x % 2 = 1 := by omega
  by_cases exactx : x = G z / U
  · exact f.sweep z x (by omega) exactx b1 (cx 0).2 (cx.stays L)
  have bd : x ≤ G z / U := (Nat.le_div_iff_mul_le f.scale).mpr (by rw [mul_comm]; exact a)
  have gap := (Nat.le_div_iff_mul_le f.scale).mp (show x+1 ≤ G z / U by omega)
  rw [Nat.add_mul,one_mul] at gap
  have d : 2*T x = 3*x+1 := by rw [T]; split <;> omega
  refine ⟨1,by decide,by decide,?_⟩
  have g := f.edge z 1 le_rfl
  simp only [iterate_one, odds, b1, Nat.add_zero, pow_one] at g ⊢
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [mul_left_comm,d,mul_add,mul_one,mul_left_comm,mul_comm U x]
  omega

theorem reach (f : Certificate D U q h K L G) (cx : Clear D x)
    (start : U*x ≤ G z) (N : ℕ) :
    ∃ i y : ℕ, N ≤ i ∧ i ≤ N+9 ∧ y+i*h = z+q*odds i x ∧ U*T^[i] x ≤ G y := by
  induction N with
  | zero => exact ⟨0,z,le_rfl,by decide,by simp [odds],start⟩
  | succ N ih =>
    obtain ⟨i,y,l,r,e,g⟩ := ih
    by_cases w : N+1 ≤ i
    · exact ⟨i,y,w,by omega,e,g⟩
    obtain ⟨s,p,d,m⟩ := usable f g (cx.onward i)
    unfold target at m
    split at m
    · rename_i v
      refine ⟨i+s,y+q*odds s (T^[i] x)-s*h,by omega,by omega,?_,?_⟩
      · rw [odds_cat,Nat.mul_add,Nat.add_mul]
        omega
      · rw [add_comm,iterate_add_apply]
        exact m
    · have vd := Nat.mul_le_mul_left U ((cx.onward i) s).1
      have vu := Nat.mul_pos f.scale f.floor
      omega

theorem slope (f : Certificate D U q h K L G) (ret : T^[t] x = x)
    (cx : Clear D x) : t*h ≤ q*odds t x := by
  obtain ⟨z,start⟩ := f.total x
  let m := z+q*9+1
  obtain ⟨i,y,l,r,e,_⟩ := reach f cx start (m*t)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  have od := Nat.mul_le_mul_left q ((odds_le d x).trans (show d ≤ 9 by omega))
  rw [odds_cat,odds_mul ret,repeated ret, mul_add q,add_mul,mul_assoc,
      mul_left_comm q m] at e
  by_contra! hbad
  have gap := Nat.mul_le_mul_left m (show q*odds t x + 1 ≤ t*h from hbad)
  rw [Nat.mul_add,Nat.mul_one] at gap
  have : z+q*9 < m := Nat.lt_succ_self _
  omega

def P8 : ℕ := 9767196315401
def H8 : ℕ := 6162414764360
def q8 : ℕ := 18340740190704
def h8 : ℕ := 11571718688839

theorem side8 : low B 3 2 45 H8 P8 = B + 77506492107956720343814414564119696 := by
  decide +kernel

theorem parent8 : 2^P8 < 3^H8 :=
  powered (B := B) (m := 45) (by decide) (by decide)
    (by rw [side8]; exact Nat.lt_add_of_pos_right (by decide))

theorem row8 (f : Certificate (2^71) (2^54) q8 h8 11 65536 G)
    (checked : Below (2^71)) (ret : T^[t] x = x) (pos : 0 < t) (big : 2 < x) :
    18340740190704 ≤ t ∧ 11571718688839 ≤ odds t x ∧ 29912458879543 ≤ t+odds t x := by
  have cx := clears ret pos f.floor (fun i a => high_of_below checked ret pos big t i a.le)
  have turn := slope f ret cx
  have k : odds t x ≠ 0 := by
    intro bad
    rw [bad,Nat.mul_zero] at turn
    exact (Nat.not_lt_of_le turn) (Nat.mul_pos pos (by decide))
  obtain ⟨l,r⟩ := lengths (show q8*H8 = h8*P8+1 by decide)
    (strict_det parent8 (return_sign ret pos) k) turn
  exact ⟨l,r,Nat.add_le_add l r⟩

#print axioms unshifted
#print axioms row8
end Collatz.Composite.Ten
