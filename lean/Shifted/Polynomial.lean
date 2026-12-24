import Shifted.Lattice
open Collatz.Composite.Ten

/-! Derived from P. Levchenko v1.3 Joined.Polynomial for the shifted
    variable test inspired by S. R. Bonam. Prove the row 8 rounded cubic error. -/

namespace Collatz.Composite.RowEight
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Function

variable {a b d i j m n p e : ℕ} {r : ℚ}

def C : ℕ := 2^240
def F : ℕ := 2^125
def seed : ℕ := 1766847064778490163910450044275982397557511151937206175850598025870558188
def ratio : ℚ := (seed:ℚ)/C
def gap : ℚ := 28000000000/2^125
def err : ℚ := 3000000000

theorem certificate {u v : ℕ} (vpos : 0 < v) (bp : 0 < b)
    (test : B * u < low B a b 45 n n * v) :
    (u:ℚ)/v < ((a:ℚ)/b)^n := by
  have Bp : 0 < B := by decide
  have ref : B*(u*b^n) < B*(a^n*v) := by
    calc
      _ = (B*u)*b^n := by ring
      _ < (low B a b 45 n n * v)*b^n :=
        Nat.mul_lt_mul_of_pos_right test (Nat.pow_pos bp)
      _ = low B a b 45 n n * b^n * v := by ring
      _ ≤ B*a^n * v := Nat.mul_le_mul_right v (low_valid Bp ..)
      _ = _ := by ring
  have z : 0 < (b:ℚ)^n := pow_pos (by exact_mod_cast bp) n
  rw [div_pow,div_lt_div_iff₀ (by exact_mod_cast vpos) z]
  exact_mod_cast Nat.lt_of_mul_lt_mul_left ref

theorem ratio_low : 1 ≤ ratio := by
  rw [ratio,le_div_iff₀ (by exact_mod_cast (show 0 < C by decide)),one_mul]
  exact_mod_cast (show C ≤ seed by decide)

theorem ratio_high : ratio - 1 ≤ 1/2^41 := by
  norm_num [ratio,seed,C]

theorem ratio_pos : 0 < ratio := lt_of_lt_of_le zero_lt_one ratio_low

end
end Collatz.Composite.RowEight

namespace Collatz.Composite.RowEight
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Function

variable {a b d i j m n p e : ℕ} {r : ℚ}

theorem inverse_test {u v : ℕ} (vp : 0 < v)
    (test : B * u < low B C seed 45 n n * v) :
    ((u:ℚ)/v) * ratio^n < 1 := by
  have l := certificate vp (by decide : 0 < seed) test
  have t := mul_lt_mul_of_pos_right l (pow_pos ratio_pos n)
  rw [← mul_pow, ratio, div_mul_div_cancel₀ (show (seed:ℚ) ≠ 0 by
    exact_mod_cast (show seed ≠ 0 by decide)),
    div_self (show (C:ℚ) ≠ 0 by exact_mod_cast (show C ≠ 0 by decide)),one_pow] at t
  exact t

theorem ratio_last : ratio^(q8-1) < 3 := by
  have h := inverse_test (n := q8-1) (u := 1) (v := 3) (by decide) (by decide +kernel)
  have f : (↑(1:ℕ):ℚ)/↑(3:ℕ) = 1/3 := by norm_num
  rw [f] at h
  linarith only [h]

theorem ratio_cut : (1+gap)*ratio^h8 < 2 := by
  have h := inverse_test (n := h8) (u := 28000000000+2^125) (v := 2^126) (by decide) (by decide +kernel)
  have f : (↑(28000000000+2^125:ℕ):ℚ)/↑(2^126:ℕ) = (1+gap)/2 := by norm_num [gap]
  rw [f] at h
  linarith only [h]

theorem ratio_wrap : 3*(1+gap) < 2*ratio^(q8-h8) := by
  have h := certificate (n := q8-h8) (u := 3*(28000000000+2^125)) (v := 2^126)
    (a := seed) (b := C) (by decide) (by decide) (by decide +kernel)
  have f : (↑(3*(28000000000+2^125):ℕ):ℚ)/↑(2^126:ℕ) = 3*(1+gap)/2 := by norm_num [gap]
  rw [f] at h
  change _ < 2*((seed:ℚ)/C)^(q8-h8)
  linarith only [h]

theorem ratio_bound (hj : j < q8) : ratio^j < 3 :=
  lt_of_le_of_lt (pow_le_pow_right₀ ratio_low (by omega)) ratio_last

end
end Collatz.Composite.RowEight

namespace Collatz.Composite.RowEight
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Function

variable {x t k q h p r a g j R m ℓ D W K L : ℕ}
variable {b : ℕ → ℕ}

def ideal (i : ℕ) := (F:ℚ)*ratio^i

theorem fp : 0 < (F:ℚ) := by exact_mod_cast (show 0 < F by decide)

theorem cp : 0 < (C:ℚ) := by exact_mod_cast (show 0 < C by decide)

theorem ideal_min (i : ℕ) : (F:ℚ) ≤ ideal i :=
  le_mul_of_one_le_right fp.le (one_le_pow₀ ratio_low)

theorem ideal_max (hj : j < q8) : ideal j < 3*(F:ℚ) := by
  rw [ideal,mul_comm]
  exact mul_lt_mul_of_pos_right (ratio_bound hj) fp

theorem ideal_rotate (j : ℕ) :
    (gate h8 j:ℚ) * (1+gap) * ideal j < 2 * ideal (dest q8 h8 j) := by
  have hh : h8 < q8 := by decide
  by_cases c : j < h8
  · have g : gate h8 j = 3 := by simp [gate,wrap,c]
    have w : dest q8 h8 j = q8-h8+j := by simp [dest,wrap,c];omega
    rw [g,w,ideal,ideal,pow_add]
    push_cast
    have e := mul_lt_mul_of_pos_right ratio_wrap (mul_pos fp (pow_pos ratio_pos j))
    rw [mul_assoc (2:ℚ), mul_left_comm (ratio^(q8-h8))] at e
    exact e
  · have g : gate h8 j = 1 := by simp [gate,wrap,c]
    have w : dest q8 h8 j = j-h8 := by simp [dest,wrap,c]
    have a : ideal j = ratio^h8 * ideal (j-h8) := by
      rw [ideal, ideal,mul_left_comm,← pow_add,Nat.add_sub_of_le (by omega)]
    rw [g,w,a, Nat.cast_one,one_mul,← mul_assoc]
    exact mul_lt_mul_of_pos_right ratio_cut (lt_of_lt_of_le fp (ideal_min _))

structure Near (b : ℕ → ℕ) : Prop where
  lower : ∀ j < q8, F ≤ b j
  upper : ∀ j < q8, (b j:ℚ) ≤ ideal j
  close : ∀ j < q8, ideal j ≤ b j + err

theorem Near.frame (p : Near b) : Frame (2^71) (2^52) q8 b := by
  refine ⟨by decide,by decide,by decide,fun j hj => ?_⟩
  rw [show (4:ℕ)*2^71*2^52 = F by decide]
  exact ⟨p.lower j hj, by exact_mod_cast (lt_of_le_of_lt (p.upper j hj) (ideal_max hj))⟩

end
end Collatz.Composite.RowEight

namespace Collatz.Composite.RowEight
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Function

variable {a b d i j m n p e : ℕ} {u v z : ℚ}

def value (n : ℕ) := (n:ℚ)/C

theorem floor_interval (m : ℕ) :
    (↑(m/C):ℚ) ≤ value m ∧ value m ≤ (↑(m/C):ℚ)+1 := by
  rw [value,le_div_iff₀ cp,div_le_iff₀ cp]
  refine ⟨by exact_mod_cast Nat.div_mul_le_self m C, ?_⟩
  rw [mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ m (by decide : 0 < C)).le

theorem round_prod (m n : ℕ) :
    value (m*n/C) ≤ value m * value n ∧
    value m * value n ≤ value (m*n/C) + 1/C := by
  have t : value m * value n = value (m*n)/C := by
    simp only [value,Nat.cast_mul,div_div,mul_div_mul_comm]
  rw [t]
  change ((↑(m*n/C):ℚ)/C ≤ value (m*n)/C) ∧ value (m*n)/C ≤ ↑(m*n/C)/↑C + 1/C
  rw [← add_div]
  exact ⟨div_le_div_of_nonneg_right (floor_interval (m*n)).1 cp.le,
    div_le_div_of_nonneg_right (floor_interval (m*n)).2 cp.le⟩

theorem mul_up (s : C ≤ m) (t : C ≤ n) : C ≤ m*n/C :=
  (Nat.le_div_iff_mul_le (by decide : 0 < C)).mpr (Nat.mul_le_mul s t)

structure Tight (i m : ℕ) (u : ℚ) : Prop where
  low : C ≤ m
  le : value m ≤ u
  hi : u ≤ 3
  bound : u ≤ value m + 8^i/C

theorem val0 (m : ℕ) : 0 ≤ value m :=
  div_nonneg (by positivity) cp.le

theorem Tight.next (t : Tight i m u) : Tight (i+1) m u := by
  have e : (8:ℚ)^i ≤ 8^(i+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  exact ⟨t.low,t.le,t.hi,t.bound.trans (add_le_add_left
    (div_le_div_of_nonneg_right e cp.le) _)⟩

theorem Tight.prod (s : Tight i m u) (t : Tight i n v) (hi : u*v ≤ 3) :
    Tight (i+1) (m*n/C) (u*v) := by
  obtain ⟨le,hi'⟩ := round_prod m n
  have u0 := (val0 m).trans s.le
  have v0 := (val0 n).trans t.le
  have z0 : 0 ≤ (8:ℚ)^i/C := div_nonneg (by positivity) cp.le
  have step : 1/(C:ℚ) ≤ 8^i/C :=
    div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 8)) cp.le
  refine ⟨mul_up s.low t.low, le.trans (mul_le_mul s.le t.le (val0 n) u0), hi,?_⟩
  have e := mul_le_mul_of_nonneg_right s.bound v0
  have f := mul_le_mul_of_nonneg_left t.bound (val0 m)
  have g := mul_le_mul_of_nonneg_right t.hi z0
  have h := mul_le_mul_of_nonneg_right (s.le.trans s.hi) z0
  rw [pow_succ,mul_comm ((8:ℚ)^i),mul_div_assoc]
  linarith only [e,f,g,h,step,hi',z0]

end
end Collatz.Composite.RowEight

namespace Collatz.Composite.RowEight
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Function

variable {a b d i j m n p e : ℕ} {u v z : ℚ}

def table : ℕ → ℕ
  | 0 => seed
  | i+1 => table i * table i / C

def block (d : ℕ) : ℕ → ℕ
  | 0 => C
  | i+1 =>
      if d / 2^i % 2 = 0 then block d i else block d i * table i / C

theorem table_tight (h : i < 45) : Tight i (table i) (ratio^(2^i)) := by
  induction i with
  | zero =>
    simp only [table,pow_zero,pow_one]
    have w : ratio^1 < 3 := ratio_bound (show 1 < q8 by decide)
    rw [pow_one] at w
    exact ⟨by decide, le_rfl, w.le, le_add_of_nonneg_right (div_nonneg zero_le_one cp.le)⟩
  | succ i ih =>
    have f := ih (by omega)
    have h' : 2^(i+1) < q8 :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : i+1 ≤ 44)) (by decide)
    have s := (ratio_bound h').le
    rw [pow_succ,pow_mul,sq] at s
    rw [table,pow_succ,pow_mul,sq]
    exact f.prod f s

theorem block_tight (d : ℕ) (h : i ≤ 45) (dv : d < q8) :
    Tight i (block d i) (ratio^(d%2^i)) := by
  induction i with
  | zero =>
    simp only [block,pow_zero,Nat.mod_one]
    have vc : value C = 1 := div_self cp.ne'
    exact ⟨le_rfl,vc.le,by norm_num,by rw [vc]; exact le_add_of_nonneg_right (div_nonneg zero_le_one cp.le)⟩
  | succ i ih =>
    have f := ih (by omega)
    have s := (ratio_bound (lt_of_le_of_lt (Nat.mod_le d (2^(i+1))) dv)).le
    rw [pow_succ,Nat.mod_mul] at s
    rw [block,pow_succ,Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one (d/2^i) with c|c
    · simp only [c,if_true,mul_zero,add_zero]
      exact f.next
    · simp only [c,one_ne_zero,if_false,mul_one,pow_add] at s ⊢
      exact f.prod (table_tight (by omega)) s

theorem block_end (h : d < q8) : Tight 45 (block d 45) (ratio^d) := by
  have t := block_tight d (le_refl 45) h
  rw [Nat.mod_eq_of_lt (lt_trans h (by decide : q8 < 2^45))] at t
  exact t

end
end Collatz.Composite.RowEight

namespace Collatz.Composite.RowEight
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Function

variable {a b d i j m n p e : ℕ} {u v z : ℚ}

def slope : ℚ := ratio-1

def iterateSeed (m : ℕ) : ℕ → ℕ
  | 0 => m
  | i+1 => iterateSeed m i * (seed - C) / C

def coeff (m i : ℕ) := F * iterateSeed m i / C

theorem slope_id : value (seed-C) = slope := by
  rw [value,Nat.cast_sub (by decide : C ≤ seed),sub_div,div_self cp.ne']
  rfl

theorem s0 : 0 ≤ slope := sub_nonneg.mpr ratio_low

theorem s1 : slope ≤ 1 :=
  ratio_high.trans (by norm_num)

theorem iter_bound (m i : ℕ) :
    value (iterateSeed m i) ≤ value m * slope^i ∧
    value m * slope^i ≤ value (iterateSeed m i) + (i:ℚ)/C := by
  induction i with
  | zero => simp [iterateSeed]
  | succ i ih =>
    have t := round_prod (iterateSeed m i) (seed-C)
    rw [slope_id] at t
    rw [iterateSeed,pow_succ,← mul_assoc]
    refine ⟨le_trans t.1 (mul_le_mul_of_nonneg_right ih.1 s0),?_⟩
    rw [Nat.cast_succ,add_div]
    calc
      _ ≤ (value (iterateSeed m i)+i/C)*slope := mul_le_mul_of_nonneg_right ih.2 s0
      _ = value (iterateSeed m i)*slope + (i:ℚ)/C*slope := by ring
      _ ≤ (value (iterateSeed m i * (seed-C)/C)+1/C) + (i:ℚ)/C :=
        add_le_add t.2 (mul_le_of_le_one_right (div_nonneg (by positivity) cp.le) s1)
      _ = _ := by ring

theorem coeff_err (i : ℕ) (h : i ≤ 3) : (F:ℚ)*((i:ℚ)/C) ≤ 1 := by
  have v : (i:ℚ) ≤ 3 := by exact_mod_cast h
  have t := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right v cp.le) fp.le
  exact t.trans (by norm_num [F,C])

theorem coeff_bounds (m i : ℕ) (hi : i ≤ 3) :
    (coeff m i:ℚ) ≤ (F:ℚ)*value m * slope^i ∧
    (F:ℚ)*value m * slope^i ≤ (coeff m i:ℚ)+2 := by
  have f : value (F*iterateSeed m i) = (F:ℚ)*value (iterateSeed m i) := by
    simp only [value,Nat.cast_mul,mul_div_assoc]
  have v := floor_interval (F*iterateSeed m i)
  rw [f] at v
  obtain ⟨a,b⟩ := iter_bound m i
  rw [mul_assoc]
  refine ⟨v.1.trans (mul_le_mul_of_nonneg_left a fp.le),?_⟩
  have g := mul_le_mul_of_nonneg_left b fp.le
  rw [mul_add] at g
  unfold coeff
  linarith only [v.2,g,coeff_err i hi]

end
end Collatz.Composite.RowEight

namespace Collatz.Composite.RowEight
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Function

variable {a b d i j m n p e : ℕ} {u v z : ℚ}

def approx (m i : ℕ) :=
  coeff m 0 * i.choose 0 + coeff m 1 * i.choose 1 +
    coeff m 2 * i.choose 2 + coeff m 3 * i.choose 3

def cubic (v : ℚ) (i : ℕ) :=
  v * slope^0 * i.choose 0 + v * slope^1 * i.choose 1 +
    v * slope^2 * i.choose 2 + v * slope^3 * i.choose 3

theorem choose_le (i j : ℕ) : i.choose j ≤ i^j := by
  induction i generalizing j with
  | zero => cases j <;> simp
  | succ i ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.choose_succ_succ]
      calc
        _ ≤ i^j + i^(j+1) := Nat.add_le_add (ih j) (ih (j+1))
        _ = i^j*(i+1) := by rw [pow_succ];ring
        _ ≤ (i+1)^j*(i+1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
        _ = _ := (pow_succ ..).symm

theorem choose_limit (i j : ℕ) (h : i ≤ 8192) :
    (i.choose j:ℚ) ≤ (8192:ℚ)^j := by
  exact_mod_cast (choose_le i j).trans (Nat.pow_le_pow_left h j)

theorem approx_le (m i : ℕ) : (approx m i:ℚ) ≤ cubic ((F:ℚ)*value m) i := by
  unfold approx cubic
  simp only [Nat.cast_add,Nat.cast_mul]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  all_goals exact mul_le_mul_of_nonneg_right (coeff_bounds m _ (by decide)).1 (Nat.cast_nonneg _)

theorem approx_err (m i : ℕ) (h : i ≤ 8192) (mhi : (F:ℚ)*value m ≤ 3*F) :
    cubic ((F:ℚ)*value m) i ≤ (approx m i:ℚ) + 2800000000 := by
  have item (j : ℕ) (hj : j ≤ 3) : (F:ℚ)*value m * slope^j * i.choose j ≤
      (coeff m j:ℚ)*i.choose j + 2*8192^j := by
    have e := mul_le_mul_of_nonneg_right (coeff_bounds m j hj).2
      (Nat.cast_nonneg (α:=ℚ) (i.choose j))
    rw [add_mul] at e
    exact e.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (choose_limit i j h) (by norm_num : (0:ℚ) ≤ 2)) _)
  have ch : (i.choose 3:ℚ) ≤ 92000000000 := by
    have e := Nat.descFactorial_eq_factorial_mul_choose 8192 3
    norm_num [Nat.descFactorial,Nat.factorial] at e
    have d : i.choose 3 ≤ 92000000000 := (Nat.choose_le_choose 3 h).trans (by omega)
    exact_mod_cast d
  have tightSlope : slope ≤ (6:ℚ)/10^14 := by norm_num [slope,ratio,seed,C]
  have third : (F:ℚ)*value m*slope^3*i.choose 3 ≤ 2600000000 := by
    have sc := pow_le_pow_left₀ s0 tightSlope 3
    have h1 := mul_le_mul mhi sc (pow_nonneg s0 3) (by positivity)
    have h2 := mul_le_mul h1 ch (Nat.cast_nonneg _) (by positivity)
    exact h2.trans (by norm_num [F])
  have good : (0:ℚ) ≤ (coeff m 3:ℚ)*i.choose 3 := by positivity
  unfold approx cubic
  simp only [Nat.cast_add,Nat.cast_mul]
  linarith only [item 0 (by decide),item 1 (by decide),item 2 (by decide),third,good]

end
end Collatz.Composite.RowEight

namespace Collatz.Composite.RowEight
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Function

variable {a b d i j m n p e : ℕ} {u v z : ℚ}

theorem cubic_step (v : ℚ) (i : ℕ) :
    cubic v (i+1) + v * slope^4 * i.choose 3 = cubic v i * ratio := by
  have t : ratio = 1+slope := by unfold slope;ring
  simp only [cubic, Nat.choose_succ_succ, Nat.choose_zero_right,Nat.cast_one,
    Nat.cast_add, t]
  ring

theorem cubic_zero (v : ℚ) : cubic v 0 = v := by simp [cubic]

theorem remainder (l : 0 ≤ v) (u : v ≤ 3*(F:ℚ)) (h : i ≤ 8192) :
    0 ≤ v*slope^4*i.choose 3 ∧ v*slope^4*i.choose 3 ≤ 3 := by
  have c := choose_limit i 3 h
  have w : slope^4 ≤ ((1:ℚ)/2^41)^4 := pow_le_pow_left₀ s0 ratio_high 4
  have a : v*slope^4 ≤ 3*(F:ℚ)*((1:ℚ)/2^41)^4 := mul_le_mul u w
    (pow_nonneg s0 4) (mul_nonneg (by norm_num) fp.le)
  refine ⟨mul_nonneg (mul_nonneg l (pow_nonneg s0 _)) (Nat.cast_nonneg _),?_⟩
  have m := mul_le_mul a c (Nat.cast_nonneg _) (by have := fp; positivity)
  exact m.trans (by norm_num [F])

theorem cubic_bound (l : 0 ≤ v) (u : v ≤ 3*(F:ℚ)) (h : i ≤ 8192) :
    cubic v i ≤ v*ratio^i ∧ v*ratio^i ≤ cubic v i + 3*i*ratio^i := by
  induction i with
  | zero => simp [cubic_zero]
  | succ i ih =>
    obtain ⟨x,y⟩ := ih (by omega)
    have a := mul_le_mul_of_nonneg_right x ratio_pos.le
    have b := mul_le_mul_of_nonneg_right y ratio_pos.le
    have r := remainder l u (by omega : i ≤ 8192)
    have e := cubic_step v i
    have w : (1:ℚ) ≤ ratio^i*ratio := by rw [← pow_succ];exact one_le_pow₀ ratio_low
    rw [pow_succ,Nat.cast_succ]
    constructor
    · linarith only [a,r.1,e]
    · linarith only [b,r.2,e,w]

end
end Collatz.Composite.RowEight

namespace Collatz.Composite.RowEight
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Function

variable {a b d i j m n p e : ℕ} {u v z : ℚ}

def start (d : ℕ) := (F:ℚ)*value (block d 45)

theorem start_close (hd : d < q8) :
    0 ≤ start d ∧ start d ≤ ideal d ∧ ideal d ≤ start d + 1048576 := by
  obtain ⟨_,l,_,u⟩ := block_end hd
  refine ⟨mul_nonneg fp.le (val0 _),mul_le_mul_of_nonneg_left l fp.le,?_⟩
  have a := mul_le_mul_of_nonneg_left u fp.le
  rw [mul_add,show (F:ℚ) * (8^45/C) = (1048576:ℚ) by norm_num [F,C]] at a
  exact a

theorem floor_cut (hd : d < q8) (i : ℕ) : F ≤ approx (block d 45) i := by
  have t := (block_end hd).low
  have k : F ≤ coeff (block d 45) 0 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < C)).mpr (Nat.mul_le_mul_left F t)
  unfold approx
  rw [Nat.choose_zero_right,mul_one]
  omega

theorem whole_block (hd : d < q8) (hi : i ≤ 8192) :
    (approx (block d 45) i:ℚ) ≤ ideal (d+i) ∧
    ideal (d+i) ≤ (approx (block d 45) i:ℚ)+err := by
  obtain ⟨p,l,u⟩ := start_close hd
  have a := l.trans (ideal_max hd).le
  obtain ⟨x,y⟩ := cubic_bound p a hi
  have r : 0 ≤ ratio^i := pow_nonneg ratio_pos.le _
  have s : ratio^i ≤ 3 := (ratio_bound (lt_of_le_of_lt hi (by decide))).le
  have t : (i:ℚ) ≤ 8192 := by exact_mod_cast hi
  rw [show ideal (d+i) = ideal d * ratio^i by rw [ideal,ideal,pow_add,mul_assoc]]
  constructor
  · exact (approx_le _ _).trans (x.trans (mul_le_mul_of_nonneg_right l r))
  · have c := mul_le_mul_of_nonneg_right u r
    have e : cubic (start d) i ≤ (approx (block d 45) i:ℚ) + 2800000000 :=
      approx_err _ _ hi a
    have ir : (i:ℚ)*ratio^i ≤ 8192*3 := mul_le_mul t s r (by norm_num)
    unfold err
    linarith only [c,e,y,ir,s]

end
end Collatz.Composite.RowEight

namespace Collatz.Composite.RowEight
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Function

variable {x t k q h p r a g j R m ℓ D W K L : ℕ}

def printed (j : ℕ) := approx (block (j/8192*8192) 45) (j%8192)

theorem generator : Near printed := by
  have v (j : ℕ) (hj : j < q8) :
      F ≤ printed j ∧ (printed j:ℚ) ≤ ideal j ∧ ideal j ≤ (printed j:ℚ)+err := by
    have d := lt_of_le_of_lt (Nat.div_mul_le_self j 8192) hj
    have i := Nat.mod_lt j (by decide : 0 < 8192)
    have f := whole_block d i.le
    rw [Nat.div_add_mod'] at f
    exact ⟨floor_cut d _,f⟩
  exact ⟨fun j hj => (v j hj).1,fun j hj => (v j hj).2.1,fun j hj => (v j hj).2.2⟩


theorem stronger_last : ratio^(q8-1) < 3-(3:ℚ)/F := by
  have h := inverse_test (n := q8-1) (u := F) (v := 3*F-3) (by decide) (by decide +kernel)
  norm_num [F] at h ⊢
  linarith only [h]

theorem precise_upper {j : ℕ} (hj : j < q8) : printed j ≤ 3*(F-1) := by
  have h := lt_of_le_of_lt (pow_le_pow_right₀ ratio_low (by omega : j ≤ q8-1)) stronger_last
  have e := mul_lt_mul_of_pos_left h fp
  have r := generator.upper _ hj
  rw [ideal] at r
  have y := r.trans e.le
  norm_num [F] at y ⊢
  exact_mod_cast y

end
end Collatz.Composite.RowEight
