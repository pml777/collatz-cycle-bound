import Joined.Grid
import Joined.Orbit

/-! Transport of levels through a list and iteration around a returning orbit. -/

namespace Collatz.Composite
noncomputable section
set_option autoImplicit false

open Function

variable {x t k q h p r a g j R m ℓ D W K L : ℕ}
variable {i d u v n : ℕ} {a₁ a₂ lo : ℤ} {R₀ : ℕ → ℤ → Prop}

def addr (q h x n : ℕ) (a : ℤ) := a + (q:ℤ)*odds n x - (h:ℤ)*n

theorem odds_le (t x : ℕ) : odds t x ≤ t := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [odds]; specialize ih (T x); omega

theorem odds_cat (t u x : ℕ) :
    odds (t+u) x = odds t x + odds u (T^[t] x) := by
  induction t generalizing x with
  | zero => simp [odds]
  | succ t ih =>
    rw [Nat.succ_add,odds,odds,iterate_succ_apply,ih,Nat.add_assoc]

theorem odds_mul (ret : T^[t] x = x) (m : ℕ) : odds (m*t) x = m*odds t x := by
  induction m with
  | zero => simp [odds]
  | succ m ih => rw [Nat.succ_mul,odds_cat,repeated ret,ih,Nat.succ_mul]

theorem addr_cat (q h x t u : ℕ) (a : ℤ) :
    addr q h x (t+u) a = addr q h (T^[t] x) u (addr q h x t a) := by
  simp only [addr,odds_cat, Nat.cast_add]
  ring

theorem date_mod (ret : T^[t] x = x) (n : ℕ) : T^[n] x = T^[n%t] x := by
  have e : T^[n%t+n/t*t] x = T^[n%t] x := by rw [iterate_add_apply,repeated ret]
  simpa only [mul_comm (n/t) t,Nat.mod_add_div] using e

theorem index_mod (ret : T^[t] x = x)
    (turn : h*t = q*odds t x + r) (n : ℕ) (a : ℤ) :
    addr q h x n a = addr q h x (n%t) a - (n/t : ℕ) * (r:ℤ) := by
  have e : odds n x = n/t*odds t x + odds (n%t) x := by
    conv => lhs;rw [← Nat.div_add_mod' n t]
    rw [odds_cat,odds_mul ret,repeated ret]
  have te : (h:ℤ)*t = (q:ℤ)*odds t x + r := by exact_mod_cast turn
  have ne : ((n/t:ℕ):ℤ)*t+(n%t:ℕ) = n := by exact_mod_cast Nat.div_add_mod' n t
  unfold addr
  rw [e,Nat.cast_add,Nat.cast_mul]
  linear_combination -(n/t:ℕ)*te + h*ne

end
end Collatz.Composite

namespace Collatz.Composite
noncomputable section
set_option autoImplicit false

open Function

variable {x t k q h p r a g j R m ℓ D W K L : ℕ}
variable {b : ℕ → ℕ}
variable {n u i y z U v w a' : ℕ}

def Clear (D x : ℕ) : Prop := ∀ i : ℕ, D ≤ T^[i] x ∧ T^[i] x % 3 ≠ 0

theorem Clear.onward (c : Clear D x) (m : ℕ) : Clear D (T^[m] x) := by
  intro i
  rw [← iterate_add_apply]
  exact c (i+m)

theorem Clear.stays (c : Clear D x) (L : ℕ) : High D L x :=
  fun i _ => (c i).1

theorem zero3 (h : T^[n] x % 3 = 0) : x % 3 = 0 ∧ 2^n * T^[n] x = x := by
  induction n generalizing x with
  | zero => simpa using h
  | succ n ih =>
    rw [iterate_succ_apply] at h ⊢
    obtain ⟨l,r⟩ := ih h
    rw [pow_succ', mul_assoc,r]
    unfold T at l ⊢
    split at l <;> rename_i v <;> simp only [v, if_true, if_false] <;> omega

theorem clears (ret : T^[t] x = x) (tp : 0 < t) (dp : 0 < D)
    (all : ∀ i < t, D ≤ T^[i] x) : Clear D x := by
  have high := return_high ret all tp
  have xp : 0 < x := lt_of_lt_of_le dp (high 0 0 le_rfl)
  intro i
  refine ⟨high i i le_rfl,fun bad => ?_⟩
  have e : T^[t] x % 3 = 0 := by rw [ret]; exact (zero3 bad).1
  have v := (zero3 e).2
  rw [ret] at v
  have lt : 1 < 2^t := one_lt_pow₀ (by decide : 1 < 2) tp.ne'
  have := Nat.mul_lt_mul_of_pos_right lt xp
  omega

end
end Collatz.Composite

namespace Collatz.Composite
noncomputable section
set_option autoImplicit false

open Function

variable {x t k q h p r a g j R m ℓ D W K L : ℕ}
variable {b : ℕ → ℕ}
variable {n u i y z U v w a' : ℕ}
variable {A A' A'' : ℕ → ℕ → Prop}

def Pass (D n a : ℕ) (A A' : ℕ → ℕ → Prop) : Prop :=
  ∀ x ℓ, Clear D x → A x ℓ → ∃ z, z+a = ℓ+odds n x ∧ A' (T^[n] x) z

theorem Pass.change (d : ∀ x ℓ, Clear D x → A x ℓ → A' x ℓ) :
    Pass D 0 0 A A' := by
  intro x ℓ c e
  exact ⟨ℓ,rfl,d x ℓ c e⟩

theorem Pass.cat (f : Pass D n a A A') (g : Pass D m a' A' A'') :
    Pass D (n+m) (a+a') A A'' := by
  intro x ℓ c e
  obtain ⟨p,hp,f'⟩ := f x ℓ c e
  obtain ⟨r,hr,g'⟩ := g (T^[n] x) p (c.onward n) f'
  refine ⟨r,?_,?_⟩
  · rw [odds_cat]
    omega
  · rw [add_comm,iterate_add_apply]
    exact g'

theorem Pass.repeat (p : Pass D n a A A) (s : ℕ) : Pass D (s*n) (s*a) A A := by
  induction s with
  | zero =>
    rw [zero_mul,zero_mul]
    exact Pass.change (fun _ _ _ e => e)
  | succ s ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact ih.cat p

theorem Pass.turn (p : Pass D n a A A) (initial : ∃ ℓ, A x ℓ)
    (ret : T^[t] x = x) (c : Clear D x) :
    t*a ≤ n*odds t x := by
  classical
  obtain ⟨ℓ,e,r⟩ := p.repeat t x (Nat.find initial) c (Nat.find_spec initial)
  rw [mul_comm t n, repeated ret] at r
  rw [mul_comm t n, odds_mul ret] at e
  have := Nat.find_min' initial r
  omega

end
end Collatz.Composite

namespace Collatz.Composite
noncomputable section
set_option autoImplicit false

open Function

variable {x t k q h p r a g j R m ℓ D W K L : ℕ}
variable {b : ℕ → ℕ}
variable {n u i y z U v w a' : ℕ}
variable {C' A M : ℕ → ℕ} {S : ℕ → ℕ → Prop} {R' : ℕ → ℕ → ℕ → Prop}

theorem Pass.enough (p : Pass D n a S S) (first : S x ℓ)
    (ret : T^[t] x = x) (c : Clear D x) :
    t*a ≤ n*odds t x := by
  obtain ⟨y,e,_⟩ := p.repeat ((ℓ+1)*t) x ℓ c first
  rw [mul_assoc, mul_assoc (ℓ+1) t n,mul_comm t n,←mul_assoc (ℓ+1) n t,
      odds_mul ret, mul_assoc] at e
  by_contra! h
  have b := Nat.mul_le_mul_left (ℓ+1) (show n*odds t x+1 ≤ t*a from h)
  rw [mul_add,mul_one] at b
  omega

structure Tour (D n a : ℕ) (A : ℕ → ℕ) (R' : ℕ → ℕ → ℕ → Prop) : Prop where
  start : A 0 = 0
  stop : A n = a
  reopen : R' n = R' 0
  first : ∀ x, ∃ ℓ, R' 0 x ℓ
  rise : ∀ i < n, A i ≤ A (i+1)
  pass : ∀ i < n, Pass D 1 (A (i+1) - A i) (R' i) (R' (i+1))

theorem Tour.interval (f : Tour D n a A R') (hi : i ≤ n) :
    Pass D i (A i) (R' 0) (R' i) := by
  induction i with
  | zero =>
    rw [f.start]
    exact Pass.change (fun _ _ _ a => a)
  | succ i ih =>
    have h := (ih (Nat.le_of_succ_le hi)).cat (f.pass i hi)
    rwa [Nat.add_sub_of_le (f.rise i hi)] at h

theorem Tour.turn (f : Tour D n a A R') (ret : T^[t] x = x)
    (pos : 0 < t) (dp : 0 < D) (all : ∀ i < t, D ≤ T^[i] x) :
    t*a ≤ n*odds t x := by
  have p := f.interval le_rfl
  rw [f.stop,f.reopen] at p
  obtain ⟨_,z⟩ := f.first x
  exact p.enough z ret (clears ret pos dp all)

end
end Collatz.Composite

namespace Collatz.Composite
noncomputable section
set_option autoImplicit false

open Function

variable {x t k q h p r a g j R m ℓ D W K L : ℕ}
variable {b : ℕ → ℕ}
variable {n u i y z U v w a' : ℕ}
variable {c d f y' r' : ℕ}

def ang (q h i : ℕ) := (q-i*h%q)%q
def revs (q h i : ℕ) := i*h/q + if i*h%q = 0 then 0 else 1

theorem ang_range (qp : 0 < q) (h i : ℕ) : ang q h i < q :=
  Nat.mod_lt _ qp

theorem ang_eq (qp : 0 < q) (h i : ℕ) : ang q h i + i*h = q*revs q h i := by
  have e := Nat.div_add_mod (i*h) q
  have z := Nat.mod_lt (i*h) qp
  unfold ang revs
  rw [mul_add]
  split <;> rename_i r
  · rw [r,Nat.sub_zero,Nat.mod_self,mul_zero]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : q-i*h%q < q), mul_one]
    omega

theorem ang_shift (hh : h < q) (i : ℕ) :
    ang q h (i+1) = dest q h (ang q h i) ∧
    revs q h (i+1) = revs q h i + wrap h (ang q h i) := by
  have qp : 0 < q := by omega
  obtain ⟨l,r⟩ := index_rule hh (ang_range qp h i)
  have f := ang_eq qp h i
  have g := ang_eq qp h (i+1)
  have j := ang_range qp h (i+1)
  rw [Nat.succ_mul] at g
  have d : dest q h (ang q h i) + (i*h+h) =
      q*(revs q h i + wrap h (ang q h i)) := by
    rw [mul_add]
    omega
  have s (a b x y t : ℕ) (A : a < q) (B : b < q) (X : a + t = q*x)
      (Y : b + t = q*y) : a = b ∧ x = y := by
    rcases lt_trichotomy x y with u|u|u
    · have h := Nat.mul_le_mul_left q (show x+1 ≤ y from u)
      rw [mul_add,mul_one] at h
      omega
    · subst y
      omega
    · have h := Nat.mul_le_mul_left q (show y+1 ≤ x from u)
      rw [mul_add,mul_one] at h
      omega
  exact s _ _ _ _ _ j l g d

end
end Collatz.Composite

namespace Collatz.Composite
noncomputable section
set_option autoImplicit false

open Function

variable {x t k q h p r a g j R m ℓ D W K L : ℕ}
variable {b : ℕ → ℕ}
variable {n u i y z U v w a' : ℕ}
variable {A A' A'' : ℕ → ℕ → Prop}

def Old (W : ℕ) (b : ℕ → ℕ) (j x ℓ : ℕ) := W * X x ≤ 3^ℓ * b j

theorem Frame.enter (f : Frame D W q b) (x : ℕ) : ∃ ℓ, Old W b 0 x ℓ := by
  have pos : 0 < b 0 :=
    (Nat.mul_pos (Nat.mul_pos (by decide) f.dp) f.wp).trans_le (f.band 0 f.qp).1
  exact ⟨W * X x,le_trans (Nat.lt_pow_self (n := W * X x) (a := 3) (by decide)).le
    (Nat.le_mul_of_pos_right _ pos)⟩

theorem Frame.arrow (f : Frame D W q b) (hh : h < q)
    (s : Safe D W q h L b) (hj : j < q) :
    Pass D 1 (wrap h j) (Old W b j) (Old W b (dest q h j)) := by
  intro x ℓ c e
  have w := Nat.mul_le_mul_right (3^(x%2)) (s j hj ℓ x (c.stays L) e)
  rw [gate] at w
  have fac : 3^(wrap h j) * (W * X (T x)) ≤ 3^(ℓ+x%2) * b (dest q h j) := by
    rw [exact_step,pow_add]
    convert w using 1 <;> ring
  obtain ⟨l,p⟩ := f.level (index_rule hh hj).1 (c 1).1 fac
  refine ⟨ℓ + x%2 - wrap h j,?_,p⟩
  simp only [odds,add_zero]
  omega

theorem Frame.span (f : Frame D W q b) (hh : h < q)
    (s : Safe D W q h L b) (hj : j < q) (n : ℕ) :
    ∃ r < q, ∃ a : ℕ, r + n*h = j + q*a ∧
      Pass D n a (Old W b j) (Old W b r) := by
  induction n with
  | zero =>
    exact ⟨j,hj,0,by simp,Pass.change (fun _ _ _ a => a)⟩
  | succ n ih =>
    obtain ⟨r,hr,v,e,p⟩ := ih
    obtain ⟨hs,d⟩ := index_rule hh hr
    refine ⟨_,hs,_,?_,p.cat (f.arrow hh s hr)⟩
    rw [Nat.succ_mul, mul_add q v]
    omega

end
end Collatz.Composite

namespace Collatz.Composite
noncomputable section
set_option autoImplicit false

open Function

variable {x t k q h p r a g j R m ℓ D W K L : ℕ}
variable {b : ℕ → ℕ}
variable {n u i y z U v w a' : ℕ}
variable {C' A M : ℕ → ℕ} {S : ℕ → ℕ → Prop} {R' : ℕ → ℕ → ℕ → Prop}

theorem revs_zero (q h : ℕ) : revs q h 0 = 0 := by simp [revs]

theorem ang_zero (q h : ℕ) : ang q h 0 = 0 := by simp [ang]

theorem ang_last (q h : ℕ) : ang q h q = 0 := by simp [ang]

theorem revs_last (qp : 0 < q) (h : ℕ) : revs q h q = h := by
  have p := ang_eq qp h q
  rw [ang_last,zero_add] at p
  exact (Nat.eq_of_mul_eq_mul_left qp p).symm

theorem revs_mono (hh : h < q) (i : ℕ) : revs q h i ≤ revs q h (i+1) := by
  rw [(ang_shift hh i).2]
  exact Nat.le_add_right _ _

theorem Frame.tour (f : Frame D W q b) (hh : h < q) (s : Safe D W q h L b) :
    Tour D q h (revs q h) (fun i => Old W b (ang q h i)) := by
  refine ⟨revs_zero ..,revs_last f.qp h,by simp [ang_last,ang_zero],?_,
    fun i _ => revs_mono hh i,?_⟩
  · rw [ang_zero]
    exact f.enter
  intro i _
  rw [(ang_shift hh i).1,(ang_shift hh i).2, Nat.add_sub_cancel_left]
  exact f.arrow hh s (ang_range f.qp ..)

theorem pure_gate (f : Frame (2^71) (2^52) q₂ b)
    (s : Safe (2^71) (2^52) q₂ h₂ L b)
    (ret : T^[t] x = x) (pos : 0 < t) (all : ∀ i < t, 2^71 ≤ T^[i] x) :
    Bound t (odds t x) :=
  row_gate ret pos ((f.tour (by decide) s).turn ret pos f.dp all)

end
end Collatz.Composite
