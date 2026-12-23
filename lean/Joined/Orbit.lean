import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Shortcut iterates, exact power comparisons, and the verified floor. -/

namespace Collatz
open Function

def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3*n+1)/2

@[simp] theorem T_one : T 1 = 2 := rfl
@[simp] theorem T_double (x : ℕ) : T (2*x) = x := by unfold T; split <;> omega
theorem T_pos {x : ℕ} (h : 0 < x) : 0 < T x := by unfold T; split <;> omega

end Collatz

namespace Collatz.Composite
noncomputable section
set_option autoImplicit false

open Function

def low (B a b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, u, v => if u = 0 ∧ v = 0 then B else 0
  | m+1, u, v =>
    (low B a b m (u/2) (v/2))^2 * a^(u%2) / (B * b^(v%2))

theorem split_pow (a u : ℕ) : a^u = (a^(u/2))^2 * a^(u%2) := by
  rw [← pow_mul, ← pow_add, Nat.div_add_mod']

theorem low_valid {B : ℕ} (hB : 0 < B) (a b m u v : ℕ) :
    low B a b m u v * b^v ≤ B * a^u := by
  induction m generalizing u v with
  | zero =>
    rw [low]
    split
    · obtain ⟨rfl,rfl⟩ := ‹u = 0 ∧ v = 0›
      simp
    · simp
  | succ m ih =>
    let z := low B a b m (u/2) (v/2)
    let w := low B a b (m+1) u v
    have div : w * (B * b^(v%2)) ≤ z^2 * a^(u%2) := Nat.div_mul_le_self ..
    have sq : (z * b^(v/2))^2 ≤ (B * a^(u/2))^2 := Nat.pow_le_pow_left (ih _ _) _
    apply Nat.le_of_mul_le_mul_left _ hB
    calc
      B * (w * b^v) = w * (B * b^(v%2)) * (b^(v/2))^2 := by rw [split_pow b v]; ring
      _ ≤ z^2 * a^(u%2) * (b^(v/2))^2 := Nat.mul_le_mul_right _ div
      _ = (z * b^(v/2))^2 * a^(u%2) := by ring
      _ ≤ (B * a^(u/2))^2 * a^(u%2) := Nat.mul_le_mul_right _ sq
      _ = B * (B * a^u) := by rw [split_pow a u]; ring

theorem powered {B a b m u v : ℕ} (hB : 0 < B) (hb : 0 < b)
    (test : B < low B a b m u v) : b^v < a^u := by
  have hh := Nat.mul_lt_mul_of_pos_right test (Nat.pow_pos (n := v) hb)
  exact Nat.lt_of_mul_lt_mul_left (hh.trans_le (low_valid hB a b m u v))

end
end Collatz.Composite

namespace Collatz.Composite
noncomputable section
set_option autoImplicit false

open Function

variable {x t k q h p r a g j R m ℓ D W K L : ℕ}

def X (x : ℕ) := 4*x+1

def odds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => x%2 + odds n (T x)

def High (D L x : ℕ) : Prop := ∀ n ≤ L, D ≤ T^[n] x

theorem High.start (s : High D L x) : D ≤ x := s 0 (Nat.zero_le _)

theorem High.tail (s : High D (L+1) x) : High D L (T x) := by
  intro i hi
  rw [← iterate_succ_apply]
  exact s (i+1) (by omega)

theorem High.shorten (s : High D L x) (h : m ≤ L) : High D m x :=
  fun i r => s i (le_trans r h)

theorem exact_step (x : ℕ) : X (T x) = 3^(x%2)*(2*x+1) := by
  unfold X T
  rcases Nat.mod_two_eq_zero_or_one x with h|h <;> simp [h] <;> omega

theorem strict_turn (x t : ℕ) (pos : 0 < t) :
    3^(odds t x) * X x < 2^t * X (T^[t] x) := by
  induction t generalizing x with
  | zero => omega
  | succ t ih =>
    have step : 3^(x%2) * X x < 2 * X (T x) := by
      rw [exact_step, mul_left_comm 2]
      exact Nat.mul_lt_mul_of_pos_left (by unfold X; omega) (by positivity)
    have prev : 3^(odds t (T x)) * X (T x) ≤ 2^t * X (T^[t] (T x)) := by
      rcases Nat.eq_zero_or_pos t with rfl|ht
      · simp [odds]
      · exact le_of_lt (ih (T x) ht)
    rw [odds, pow_add, pow_succ,iterate_succ_apply]
    calc
      _ = 3^(odds t (T x)) * (3^(x%2) * X x) := by ring
      _ < 3^(odds t (T x)) * (2 * X (T x)) := Nat.mul_lt_mul_of_pos_left step (by positivity)
      _ = 2 * (3^(odds t (T x)) * X (T x)) := by ring
      _ ≤ 2 * (2^t * X (T^[t] (T x))) := Nat.mul_le_mul_left 2 prev
      _ = _ := by ring

theorem return_sign (ret : T^[t] x = x) (pos : 0 < t) :
    3^(odds t x) < 2^t := by
  have h := strict_turn x t pos
  rw [ret] at h
  exact Nat.lt_of_mul_lt_mul_right h

theorem return_high (ret : T^[t] x = x) (all : ∀ i < t, D ≤ T^[i] x)
    (pos : 0 < t) (L : ℕ) : High D L x := by
  suffices v : ∀ i : ℕ, D ≤ T^[i] x from fun i _ => v i
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases b : i < t
    · exact all i b
    have e : T^[i] x = T^[i-t] x := by
      calc
        _ = T^[i-t+t] x := by rw [Nat.sub_add_cancel (by omega)]
        _ = _ := by rw [iterate_add_apply,ret]
    rw [e]
    exact ih _ (by omega)

end
end Collatz.Composite

namespace Collatz.Composite
noncomputable section
set_option autoImplicit false

open Function

variable {x t k q h p r a g j R m ℓ D W K L : ℕ}
variable {b : ℕ → ℕ}

def wrap (h j : ℕ) := if j < h then 1 else 0
def dest (q h j : ℕ) := j + q * wrap h j - h
def gate (h j : ℕ) := 3^(wrap h j)

theorem index_rule (hh : h < q) (hj : j < q) :
    dest q h j < q ∧ dest q h j + h = j + q * wrap h j := by
  unfold dest wrap
  split <;> simp only [mul_zero,mul_one] <;> omega

def Guard (W q h K : ℕ) (b : ℕ → ℕ) : Prop :=
  ∀ j < q, gate h j * (3^K * b j + W) ≤ 2 * (3^K * b (dest q h j))

def Drops (D L x : ℕ) : Prop := ∃ i ≤ L, T^[i] x < D

def Filter (D W q h K L : ℕ) (b : ℕ → ℕ) : Prop :=
  ∀ j < q, ∀ ℓ < K, ∀ x ≥ D, W * X x ≤ 3^ℓ * b j →
    3^ℓ * b (dest q h j) < gate h j * W * (2*x+1) → Drops D L x

def Safe (D W q h L : ℕ) (b : ℕ → ℕ) : Prop :=
  ∀ j < q, ∀ ℓ x, High D L x → W * X x ≤ 3^ℓ * b j →
    gate h j * W * (2*x+1) ≤ 3^ℓ * b (dest q h j)

theorem extended (g : Guard W q h K b) (hj : j < q) (hℓ : K ≤ ℓ) :
    gate h j * (3^ℓ * b j + W) ≤ 2 * (3^ℓ * b (dest q h j)) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hℓ
  rw [pow_add]
  have hw : W ≤ 3^i * W := Nat.le_mul_of_pos_left W (by positivity)
  have f := Nat.mul_le_mul_right (3^i) (g j hj)
  calc
    _ ≤ gate h j * (3^K * 3^i * b j + 3^i * W) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left hw _)
    _ = gate h j * (3^K * b j + W) * 3^i := by ring
    _ ≤ _ := f
    _ = _ := by ring

theorem carry (g : Guard W q h K b) (d : Filter D W q h K L b) :
    Safe D W q h L b := by
  intro j hj ℓ x s admitX
  rcases Nat.lt_or_ge ℓ K with z|z
  · by_contra! h'
    obtain ⟨i,hi,hx⟩ := d j hj ℓ z x s.start admitX h'
    exact Nat.not_lt_of_le (s i hi) hx
  · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    calc
      _ = gate h j * (W * X x + W) := by unfold X; ring
      _ ≤ gate h j * (3^ℓ * b j + W) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right admitX W)
      _ ≤ _ := extended g hj z

end
end Collatz.Composite

namespace Collatz.Composite
noncomputable section
set_option autoImplicit false

open Function

variable {x t k q h p r a g j R m ℓ D W K L : ℕ}

def Below (D : ℕ) : Prop := ∀ n : ℕ, 0 < n → n < D → ∃ j : ℕ, T^[j] n = 1

theorem repeated (ret : T^[t] x = x) (m : ℕ) : T^[m*t] x = x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul,iterate_add_apply,ret,ih]

theorem low_tail (i : ℕ) : T^[i] 1 ≤ 2 := by
  induction i with
  | zero => exact Nat.le_succ 1
  | succ i ih =>
    rw [iterate_succ_apply']
    generalize T^[i] 1 = a at *
    have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases this with e|e|e <;> rw [e] <;> decide

theorem never_one (ret : T^[t] x = x) (pos : 0 < t) (nontrivial : 2 < x) (i : ℕ) :
    T^[i] x ≠ 1 := by
  intro hi
  have s := low_tail (i*t-i)
  rw [← hi,← iterate_add_apply,Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ pos),repeated ret] at s
  omega

theorem high_of_below (checked : Below D) (ret : T^[t] x = x) (pos : 0 < t)
    (nontrivial : 2 < x) (L : ℕ) : High D L x := by
  have v (n : ℕ) : 0 < T^[n] x := by
    induction n with
    | zero => simpa using (by omega : 0 < x)
    | succ n ih => rw [iterate_succ_apply']; exact T_pos ih
  intro i _
  by_contra! h
  obtain ⟨j,hj⟩ := checked _ (v i) h
  rw [← iterate_add_apply] at hj
  exact never_one ret pos nontrivial _ hj

end
end Collatz.Composite

namespace Collatz.Composite
noncomputable section
set_option autoImplicit false

open Function

variable {x t k q h p r a g j R m ℓ D W K L : ℕ}

def q₂ : ℕ := 2605281674813
def h₂ : ℕ := 1643749725074
def P : ℕ := 1193652440098
def H : ℕ := 753110839881
def B : ℕ := 2^160

theorem sideH : low B 3 2 42 H P = B + 173861507158492276439370886046364329 := by
  decide +kernel

theorem sideQ : low B 2 3 42 q₂ h₂ = B + 965662550843255967929138537019553714 := by
  decide +kernel

theorem powersH : 2^P < 3^H :=
  powered (B := B) (m := 42) (by decide) (by decide) (by rw [sideH]; exact Nat.lt_add_of_pos_right (by decide))

theorem powersQ : 3^h₂ < 2^q₂ :=
  powered (B := B) (m := 42) (by decide) (by decide) (by rw [sideQ]; exact Nat.lt_add_of_pos_right (by decide))

theorem determinant : q₂*H = h₂*P + 1 := by decide

theorem strict_det {P H : ℕ} (a : 2^P < 3^H) (d : 3^k < 2^t)
    (hk : k ≠ 0) : k*P < t*H := by
  by_contra! h
  have hh : (3^k)^H ≤ (2^t)^H := Nat.pow_le_pow_left (le_of_lt d) H
  have s : 2^(k*P) < 3^(k*H) := by
    rw [mul_comm k, mul_comm k, pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left a hk
  rw [← pow_mul, ← pow_mul] at hh
  exact Nat.not_lt_of_le ((hh.trans (Nat.pow_le_pow_right (by decide) h))) s

theorem lengths {P H : ℕ} (det : q*H = h*P+1) (odds : k*P < t*H)
    (turn : t*h ≤ q*k) : q ≤ t ∧ h ≤ k := by
  have uq := Nat.mul_le_mul_right q odds
  have uh := Nat.mul_le_mul_right h odds
  have vt := Nat.mul_le_mul_right P turn
  have vk := Nat.mul_le_mul_right H turn
  constructor
  · have eq : t*H*q = t*h*P+t := by
      calc
        _ = t*(q*H) := by ring
        _ = _ := by rw [det]; ring
    change (k*P+1)*q ≤ t*H*q at uq
    rw [eq, add_mul,one_mul,show k*P*q = q*k*P by ring] at uq
    omega
  · have eq : q*k*H = k*P*h+k := by
      calc
        _ = k*(q*H) := by ring
        _ = _ := by rw [det]; ring
    change (k*P+1)*h ≤ t*H*h at uh
    rw [eq,show t*h*H = t*H*h by ring] at vk
    rw [add_mul,one_mul] at uh
    omega

theorem row_of_power (hk : k ≠ 0) (power : 3^k < 2^t) (turn : t*h₂ ≤ q₂*k) :
    2605281674813 ≤ t ∧ 1643749725074 ≤ k ∧ 4249031399887 ≤ t + k := by
  obtain ⟨i,j⟩ := lengths determinant (strict_det powersH power hk) turn
  unfold q₂ at i
  unfold h₂ at j
  omega

end
end Collatz.Composite
