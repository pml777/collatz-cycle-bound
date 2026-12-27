import Std

/-! Arithmetic of the interval and word filters in section 3.
    These lemmas do not assert that a native program visited an entry,
    or that it computed its input words correctly. -/

namespace Residues

/-- After an analytic prefix, stride by width and shorten the last block.
    This covers every positive opening length through N. -/
theorem opening {N r first width : Nat} (hr : r ≤ N) (hw : 0 < width)
    (h : first ≤ r) :
    ∃ i j, first + i*width ≤ N ∧
      j ≤ min (width-1) (N-(first+i*width)) ∧ first + i*width + j = r := by
  refine ⟨(r-first)/width, (r-first)%width, ?_⟩
  have eq := Nat.div_add_mod (r-first) width
  rw [Nat.mul_comm width] at eq
  have lt := Nat.mod_lt (r-first) hw
  omega

/-- Disjoint integer halves cover the block without a missed endpoint. -/
theorem halve {lo hi r : Nat} (h : lo ≤ r) (g : r ≤ hi) :
    (lo ≤ r ∧ r ≤ (lo+hi)/2) ∨ ((lo+hi)/2+1 ≤ r ∧ r ≤ hi) := by omega

/-- Given aggregate rounding error in (-3,1], a true hit with scaled
    numerator z and denominator d has shifted word in [0,tau+4].
    The multiple n*B specifies the lift of the word sum. -/
theorem shifted {B tau l r d z n : Nat} (hd : 0 < d)
    (hit : z ≤ tau*d)
    (lo : n*B*d + z < (l+r+3)*d)
    (hi : (l+r)*d ≤ n*B*d + z + d) :
    n*B ≤ l+r+3 ∧ l+r+3 ≤ n*B+(tau+4) := by
  have lower := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (Nat.le_add_right _ z) lo)
  have upper : (l+r+3)*d ≤ (n*B+(tau+4))*d := by
    rw [Nat.add_mul (l+r), Nat.add_mul (n*B), Nat.add_mul tau]
    omega
  exact ⟨Nat.le_of_lt lower, Nat.le_of_mul_le_mul_right upper hd⟩

/-- A closed interval of length at most one bin width meets only
    the two endpoint keys, even when it crosses zero. -/
theorem twoKeys {width span count start x : Nat}
    (ht : 0 < width) (hs : span ≤ width) (hx : x ≤ span) :
    let B := width*count
    (start+x)%B/width = start%B/width ∨
    (start+x)%B/width = (start+span)%B/width := by
  dsimp only
  simp only [Nat.mod_mul_right_div_self]
  have low : start/width ≤ (start+x)/width :=
    (Nat.le_div_iff_mul_le ht).2 (Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.le_add_right _ _))
  have up : (start+x)/width ≤ (start+span)/width :=
    (Nat.le_div_iff_mul_le ht).2 (Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.add_le_add_left hx _))
  have last : (start+span)/width ≤ (start+width)/width :=
    (Nat.le_div_iff_mul_le ht).2 (Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.add_le_add_left hs _))
  have edge := Nat.add_div_right start ht
  rcases (show (start+x)/width = start/width ∨ (start+x)/width = (start+span)/width by omega) with e | e
  · exact Or.inl (congrArg (· % count) e)
  · exact Or.inr (congrArg (· % count) e)

/-- For an admissible pair, exclusion by the two actual endpoint keys
    rules out an exact hit. The start represents -l-3 modulo B. -/
theorem exclude {B tau count l r d z n : Nat} (hb : B = 2*tau*count)
    (hl : l+3 ≤ 2*B) (hr : r < B) (hd : 0 < d) (wide : 16 ≤ tau)
    (lo : n*B*d + z < (l+r+3)*d) (hi : (l+r)*d ≤ n*B*d + z + d)
    (left : r/(2*tau) ≠ (2*B-l-3)%B/(2*tau))
    (right : r/(2*tau) ≠ (2*B-l-3+(tau+4))%B/(2*tau)) :
    tau*d < z := by
  apply Nat.lt_of_not_ge
  intro hit
  obtain ⟨h1,h2⟩ := shifted hd hit lo hi
  let x := l+r+3-n*B
  have hx : x ≤ tau+4 := by unfold x; omega
  have lift : (2*B-l-3+x) + n*B = r+2*B := by unfold x; omega
  have recover := congrArg (· % B) lift
  simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr] at recover
  have bins := twoKeys (start := 2*B-l-3) (count := count)
    (by omega : 0 < 2*tau) (by omega : tau+4 ≤ 2*tau) hx
  dsimp only at bins
  rw [← hb, recover] at bins
  exact bins.elim left right

#print axioms Residues.opening
#print axioms Residues.halve
#print axioms Residues.exclude
end Residues
