import Joined.Orbit

/-! Single-step comparisons for the printed grid and the determinant argument. -/

namespace Collatz.Composite
noncomputable section
set_option autoImplicit false

open Function

variable {x t k q h p r a g j R m ℓ D W K L : ℕ}
variable {b : ℕ → ℕ}

structure Frame (D W q : ℕ) (b : ℕ → ℕ) : Prop where
  dp : 0 < D
  wp : 0 < W
  qp : 0 < q
  band : ∀ j < q, 4*D*W ≤ b j ∧ b j < 3*(4*D*W)

def Fits (W q : ℕ) (b : ℕ → ℕ) (x n : ℕ) : Prop :=
  ∃ j < q, ∃ ℓ : ℕ, n = j + q*ℓ ∧ W * X x ≤ 3^ℓ * b j

theorem Frame.exists_rank (f : Frame D W q b) (x : ℕ) : ∃ n, Fits W q b x n := by
  refine ⟨_,0,f.qp,W * X x,rfl,?_⟩
  have pos : 0 < b 0 :=
    (Nat.mul_pos (Nat.mul_pos (by decide) f.dp) f.wp).trans_le (f.band 0 f.qp).1
  exact le_trans (Nat.lt_pow_self (n := W * X x) (a := 3) (by decide)).le
    (Nat.le_mul_of_pos_right _ pos)

open scoped Classical in
def Frame.rank (f : Frame D W q b) (x : ℕ) := Nat.find (f.exists_rank x)

theorem Frame.spec (f : Frame D W q b) (x : ℕ) : Fits W q b x (f.rank x) := by
  classical
  exact Nat.find_spec (f.exists_rank x)

theorem Frame.min (f : Frame D W q b) {z : ℕ} (a : Fits W q b x z) : f.rank x ≤ z := by
  classical
  exact Nat.find_min' (f.exists_rank x) a

theorem Frame.mono (f : Frame D W q b) {y : ℕ} (a : x ≤ y) : f.rank x ≤ f.rank y := by
  obtain ⟨j,hj,ℓ,i,e⟩ := f.spec y
  exact f.min ⟨j,hj,ℓ,i,(Nat.mul_le_mul_left W (show X x ≤ X y by unfold X;omega)).trans e⟩

theorem Frame.level (f : Frame D W q b) (hj : j < q) (hx : D ≤ x)
    (u : 3^a * (W * X x) ≤ 3^ℓ * b j) :
    a ≤ ℓ ∧ W * X x ≤ 3^(ℓ-a) * b j := by
  have v : a ≤ ℓ := by
    by_contra! h
    have e : 4*D*W ≤ W*X x := by
      rw [mul_comm (4*D)]
      exact Nat.mul_le_mul_left _ (by unfold X;omega)
    have z := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) h) e
    rw [pow_succ, mul_assoc (3^ℓ)] at z
    have l := Nat.mul_lt_mul_of_pos_left (f.band j hj).2 (by positivity : 0 < 3^ℓ)
    exact Nat.not_le_of_lt l (z.trans u)
  refine ⟨v,Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 3^a)⟩
  rw [← mul_assoc _ _ (b j),← pow_add,Nat.add_sub_of_le v]
  exact u

end
end Collatz.Composite

namespace Collatz.Composite
noncomputable section
set_option autoImplicit false

open Function

variable {x t k q h p r a g j R m ℓ D W K L : ℕ}
variable {b : ℕ → ℕ}

theorem Frame.move (f : Frame D W q b) {y c : ℕ} (hy : D ≤ y)
    (jv : f.rank x = j + q*ℓ) (hr : r < q) (offset : r + h = j + q*a)
    (next : 3^a * (W * X y) ≤ 3^(ℓ+c) * b r) :
    f.rank y + h ≤ f.rank x + q*c := by
  obtain ⟨le,u⟩ := f.level hr hy next
  have v := Nat.add_le_add_right (f.min ⟨r, hr,ℓ+c-a,rfl,u⟩) h
  have aa : q * (ℓ+c-a) + q*a = q*ℓ + q*c := by
    rw [← mul_add,Nat.sub_add_cancel le,mul_add]
  omega

theorem Frame.step (f : Frame D W q b) (hh : h < q)
    (s : Safe D W q h L b) (live : High D L x) (next : D ≤ T x) :
    f.rank (T x) + h ≤ f.rank x + q*(x%2) := by
  obtain ⟨j,hj,ℓ,jv,u⟩ := f.spec x
  obtain ⟨hr,nn⟩ := index_rule hh hj
  apply f.move next jv hr nn
  have w := Nat.mul_le_mul_right (3^(x%2)) (s j hj ℓ x live u)
  rw [gate] at w
  rw [exact_step,pow_add]
  convert w using 1 <;> ring

def Step (D L q h : ℕ) (s : ℕ → ℕ) : Prop :=
  ∀ x, High D L x → D ≤ T x → s (T x) + h ≤ s x + q*(x%2)

theorem Step.telescopes {s : ℕ → ℕ} (J : Step D L q h s)
    (live : High D (t+L) x) :
    s (T^[t] x) + t*h ≤ s x + q*odds t x := by
  induction t generalizing x with
  | zero => simp [odds]
  | succ t ih =>
    rw [show t+1+L = t+L+1 by omega] at live
    have H := J x (live.shorten (by omega)) live.tail.start
    have I := ih live.tail
    rw [iterate_succ_apply, odds, Nat.succ_mul, mul_add]
    omega

theorem Frame.law (f : Frame D W q b) (hh : h < q)
    (g : Guard W q h K b) (d : Filter D W q h K L b) :
    Step D L q h f.rank := fun _ => f.step hh (carry g d)

theorem Frame.barrier (f : Frame D W q b) (hh : h < q)
    (g : Guard W q h K b) (d : Filter D W q h K L b)
    (live : High D (t+L) x) (e : x ≤ T^[t] x) :
    t*h ≤ q*odds t x := by
  have := f.mono e
  have := (f.law hh g d).telescopes live
  omega

end
end Collatz.Composite

namespace Collatz.Composite
noncomputable section
set_option autoImplicit false

open Function

variable {x t k q h p r a g j R m ℓ D W K L : ℕ}
variable {b : ℕ → ℕ}

def Margins (W q h K : ℕ) (b μ : ℕ → ℕ) : Prop :=
  ∀ j < q, W ≤ 3^K * μ j ∧ gate h j * (b j + μ j) ≤ 2*b (dest q h j)

def Inspected (D W q K L : ℕ) (b μ : ℕ → ℕ) : Prop :=
  ∀ j < q, ∀ ℓ < K,
    let n := 3^ℓ * b j
    W ≤ n % (4*W) → n % (4*W) + 3^ℓ * μ j ≤ 2*W → Drops D L (n/(4*W))

variable {μ : ℕ → ℕ}

theorem Margins.guard (p : Margins W q h K b μ) : Guard W q h K b := by
  intro j hj
  obtain ⟨le,u⟩ := p j hj
  calc
    _ ≤ gate h j * (3^K * b j + 3^K * μ j) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left le _)
    _ = 3^K * (gate h j * (b j + μ j)) := by ring
    _ ≤ 3^K * (2*b (dest q h j)) := Nat.mul_le_mul_left _ u
    _ = _ := by ring

theorem residue {n : ℕ} (a : W*X x ≤ n) (b : n + m < 2*(W * (2*x+1))) :
    n/(4*W) = x ∧ W ≤ n%(4*W) ∧ n%(4*W)+m < 2*W := by
  have v : W*X x = x*(4*W)+W := by unfold X;ring
  have w : 2*(W*(2*x+1)) = x*(4*W)+2*W := by ring
  rw [v] at a
  rw [w] at b
  have ct : n/(4*W) = x := Nat.div_eq_of_lt_le (by omega) (by rw [add_mul]; omega)
  have := Nat.mod_add_div n (4*W)
  rw [ct, mul_comm (4*W)] at this
  omega

theorem crossing {u v : ℕ} (margin : g*(u+m) ≤ 2*v)
    (a : W*X x ≤ R*u) (b : R*v < g*W*(2*x+1)) :
    R*u/(4*W) = x ∧ W ≤ R*u%(4*W) ∧ R*u%(4*W)+R*m < 2*W := by
  apply residue a
  apply Nat.lt_of_mul_lt_mul_left (a := g)
  calc
    _ = R*(g*(u+m)) := by ring
    _ ≤ R*(2*v) := Nat.mul_le_mul_left _ margin
    _ = 2*(R*v) := by ring
    _ < 2*(g*W*(2*x+1)) := Nat.mul_lt_mul_of_pos_left b (by decide)
    _ = _ := by ring

theorem Margins.filter (p : Margins W q h K b μ)
    (d : Inspected D W q K L b μ) : Filter D W q h K L b := by
  intro j hj ℓ e x _ a b'
  obtain ⟨id,lo,hi⟩ := crossing (p j hj).2 a b'
  exact id ▸ d j hj ℓ e lo hi.le

end
end Collatz.Composite

namespace Collatz.Composite
noncomputable section
set_option autoImplicit false

open Function

variable {x t k q h p r a g j R m ℓ D W K L : ℕ}
variable {b : ℕ → ℕ}

def Bound (t k : ℕ) : Prop :=
  3^k < 2^t ∧ t*h₂ ≤ q₂*k ∧
  2605281674813 ≤ t ∧ 1643749725074 ≤ k ∧ 4249031399887 ≤ t+k

theorem row_gate (ret : T^[t] x = x) (pos : 0 < t)
    (turn : t*h₂ ≤ q₂*odds t x) : Bound t (odds t x) := by
  have nz : odds t x ≠ 0 := by
    intro e
    rw [e,mul_zero] at turn
    exact Nat.not_lt_of_le turn (Nat.mul_pos pos (by decide))
  have p := return_sign ret pos
  exact ⟨p,turn,row_of_power nz p turn⟩

theorem cycle (f : Frame D W q b) (hh : h < q)
    (g : Guard W q h K b) (d : Filter D W q h K L b)
    (ret : T^[t] x = x) (pos : 0 < t) (all : ∀ i < t, D ≤ T^[i] x) :
    t*h ≤ q*odds t x :=
  f.barrier hh g d (return_high ret all pos _) ret.ge

theorem row2 (f : Frame (2^71) (2^52) q₂ b)
    (g : Guard (2^52) q₂ h₂ 6 b) (d : Filter (2^71) (2^52) q₂ h₂ 6 65536 b)
    (ret : T^[t] x = x) (pos : 0 < t) (all : ∀ i < t, 2^71 ≤ T^[i] x) :
    Bound t (odds t x) :=
  row_gate ret pos (cycle f (by decide) g d ret pos all)

theorem row2_inspections {μ : ℕ → ℕ} (f : Frame (2^71) (2^52) q₂ b)
    (margins : Margins (2^52) q₂ h₂ 6 b μ)
    (native : Inspected (2^71) (2^52) q₂ 6 65536 b μ)
    (checked : Below (2^71)) (ret : T^[t] x = x) (pos : 0 < t)
    (nontrivial : 2 < x) : Bound t (odds t x) :=
  row_gate ret pos (f.barrier (by decide) margins.guard (margins.filter native)
    (high_of_below checked ret pos nontrivial _) ret.ge)

end
end Collatz.Composite
