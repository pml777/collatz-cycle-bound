import Shifted.Witness
import Shifted.Polynomial

/-! The row 8 implication for the printed cubic grid. P. Levchenko's grid, extending S. R. Bonam's variable rule. -/
namespace Collatz.Composite.RowEight
open Function Ten Native
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

def m0 : ℕ := 20000000000
def G (z : ℕ) := 3^(z/q8)*printed (z%q8)
variable {z t j s c x : ℕ}

theorem qp : 0 < q8 := by decide
theorem hq : h8 < q8 := by decide
theorem entry (hj : j < q8) (l : ℕ) : G (j+q8*l) = 3^l*printed j := by
  rw [G,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ qp,
    Nat.div_eq_of_lt hj,zero_add,Nat.mod_eq_of_lt hj]

theorem lift3 (z n : ℕ) : G (z+q8*n) = 3^n*G z := by
  rw [G,G,Nat.add_mul_div_left _ _ qp,Nat.add_mul_mod_self_left,
    Nat.add_comm (z/q8),pow_add,mul_assoc]

theorem sufficient (x : ℕ) : ∃ z, U*(x-2) ≤ G z := by
  let l := U*(x-2)
  refine ⟨0+q8*l,?_⟩
  rw [entry qp]
  exact (Nat.lt_pow_self (n:=l) (a:=3) (by decide)).le.trans
    (Nat.le_mul_of_pos_right _ ((show 0 < F by decide).trans_le (generator.lower 0 qp)))

theorem rounded (hj : j < q8) :
    gate h8 j * (F+m0) * printed j ≤ 2*F*printed (dest q8 h8 j) := by
  have g : 1 ≤ gate h8 j := Nat.one_le_pow _ _ (by decide)
  have f : (F:ℚ) ≤ (gate h8 j:ℚ)*printed j := by
    exact_mod_cast (generator.lower j hj).trans (Nat.le_mul_of_pos_left _ g)
  have a := generator.upper _ hj
  have d := generator.close _ (index_rule hq hj).1
  have r := ideal_rotate j
  have h : (0:ℚ) ≤ gap := by norm_num [gap]
  have k := mul_le_mul_of_nonneg_left a
    (show (0:ℚ) ≤ (gate h8 j:ℚ)*(1+gap) by positivity)
  have b : (gate h8 j:ℚ)*((F:ℚ)+m0)*printed j ≤ 2*F*printed (dest q8 h8 j) := by
    norm_num [F,m0,gap,err] at f d r k ⊢
    linarith only [f,d,r,k]
  exact_mod_cast b

theorem single (h : h8 ≤ z) : (F+m0)*G z ≤ 2*F*G (z-h8) := by
  let j := z%q8
  let w := wrap h8 j
  let k := z/q8-w
  have hj : j < q8 := Nat.mod_lt _ qp
  have eq : j+q8*(z/q8)=z := Nat.mod_add_div z q8
  have l : w ≤ z/q8 := by
    unfold w wrap
    split
    · rename_i low
      apply (Nat.le_div_iff_mul_le qp).mpr
      rw [one_mul]
      by_contra! small
      have jz : j = z := Nat.mod_eq_of_lt small
      rw [jz] at low
      exact (Nat.not_lt_of_le h) low
    · exact Nat.zero_le _
  have zw : j+q8*(w+k)=z := by rw [show w+k=z/q8 from Nat.add_sub_of_le l,eq]
  obtain ⟨hd,ed⟩ := index_rule hq hj
  have dz : z-h8 = dest q8 h8 j + q8*k := by
    rw [mul_add] at zw
    change dest q8 h8 j + h8 = j + q8*w at ed
    omega
  rw [dz,entry hd,← zw,entry hj,pow_add]
  have r := Nat.mul_le_mul_left (3^k) (rounded hj)
  change 3^k*(3^w*(F+m0)*printed j) ≤ _ at r
  calc
    _ = 3^k*(3^w*(F+m0)*printed j) := by ring
    _ ≤ _ := r
    _ = _ := by ring

theorem several (h : s*h8 ≤ z) : (F+s*m0)*G z ≤ 2^s*F*G (z-s*h8) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.succ_mul] at h
    specialize ih (by omega)
    have r := single (z:=z-s*h8) (by omega)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < F by decide)
    calc
      _ ≤ F*((F+(s+1)*m0)*G z)+s*m0^2*G z := Nat.le_add_right _ _
      _ = (F+m0)*((F+s*m0)*G z) := by ring
      _ ≤ (F+m0)*(2^s*F*G (z-s*h8)) := Nat.mul_le_mul_left _ ih
      _ = 2^s*F*((F+m0)*G (z-s*h8)) := by ring
      _ ≤ 2^s*F*(2*F*G (z-s*h8-h8)) := Nat.mul_le_mul_left _ r
      _ = _ := by rw [Nat.sub_sub,Nat.succ_mul,pow_succ]; ring

theorem deposit (s z : ℕ) :
    F*(G z + s*(if cutoff ≤ z then bonus else 0)) ≤ (F+s*m0)*G z := by
  split
  · rename_i h
    have d : 11 ≤ z/q8 := (Nat.le_div_iff_mul_le qp).mpr h
    have l : 3^11*F ≤ G z :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) d) (generator.lower _ (Nat.mod_lt _ qp))
    calc
      _ = F*G z+s*m0*(3^11*F) := by rw [show bonus=3^11*m0 from rfl]; ring
      _ ≤ F*G z+s*m0*G z := Nat.add_le_add_left (Nat.mul_le_mul_left _ l) _
      _ = _ := by ring
  · simp only [mul_zero,add_zero]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)

theorem beyond (s z c : ℕ) :
    G (z+q8*c+q8*s-s*h8) ≤ 3^s*toCut G z s c := by
  unfold toCut Ten.target
  split
  · rename_i h
    rw [show z+q8*c+q8*s-s*h8=z+q8*c-s*h8+q8*s by omega, lift3]
  · rename_i h
    let w := z+q8*c+q8*s-s*h8
    have p : s*h8 ≤ q8*s := by rw [Nat.mul_comm q8 s]; exact Nat.mul_le_mul_left _ hq.le
    have l : w/q8 < s := by
      apply (Nat.div_lt_iff_lt_mul qp).mpr
      rw [Nat.mul_comm s q8]
      unfold w
      omega
    change G w ≤ 3^s*(F-1)
    calc
      _ ≤ 3^(w/q8)*(3*(F-1)) := Nat.mul_le_mul_left _ (precise_upper (Nat.mod_lt w qp))
      _ = 3^(w/q8+1)*(F-1) := by rw [pow_succ,mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) l)

theorem growth (z s c : ℕ) :
    3^c * (G z + s*(if cutoff ≤ z then bonus else 0)) ≤ 2^s*toCut G z s c := by
  have h : s*h8 ≤ z+q8*c+q8*s := by
    rw [Nat.mul_comm s h8]
    exact (Nat.mul_le_mul_right _ hq.le).trans (Nat.le_add_left _ _)
  have p := several h
  rw [lift3,lift3] at p
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3^s*F from Nat.mul_pos
    (by positivity) (by decide))
  calc
    _ = 3^s*3^c*(F*(G z + s*(if cutoff ≤ z then bonus else 0))) := by ring
    _ ≤ 3^s*3^c*((F+s*m0)*G z) := Nat.mul_le_mul_left _ (deposit s z)
    _ = (F+s*m0)*(3^s*(3^c*G z)) := by ring
    _ ≤ _ := p
    _ ≤ 2^s*F*(3^s*toCut G z s c) := Nat.mul_le_mul_left _ (beyond s z c)
    _ = _ := by ring

def Sweep : Prop := ∀ z, z < cutoff → let x := G z / U + 2
             x%2 = 1 → x%3 ≠ 0 → High D 65536 x → Early (G z) x

theorem bound (floor : Below (2^71)) (sweep : Sweep)
    (ret : T^[t] x = x) (pos : 0 < t) (big : 2 < x) :
    18340740190704 ≤ t ∧ 11571718688839 ≤ odds t x ∧ 29912458879543 ≤ t+odds t x :=
  row8_native (G:=G) ⟨sufficient,fun z s c _ _ _ => growth z s c,sweep⟩ floor ret pos big

#print axioms bound
end Collatz.Composite.RowEight
