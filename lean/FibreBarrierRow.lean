import FibreBarrier

/- The residue filter, the accelerated step and the determinant argument. -/
namespace Collatz.RotatingCut
open Function
set_option Elab.async false
set_option maxHeartbeats 800000

lemma restrict_int {W a b r g m x : ℕ} (gm : g*(a+m) ≤ 2*b)
    (hi : r*b < g*W*(2*x+1)) :
    r*a+r*m<W*(4*x+2) := by
  have t := Nat.mul_le_mul_left r gm
  have s : g*(r*a+r*m)<g*(W*(4*x+2)) := by linarith only [t,hi]
  exact Nat.lt_of_mul_lt_mul_left s

lemma crossing {W a b r g m x i f c z : ℕ} (gm : g*(a+m) ≤ 2*b)
    (lo : W*(4*x+1) ≤ r*a) (hi : r*b < g*W*(2*x+1))
    (za : a=4*W*i+f) (fz : r*f=4*W*c+z) (zl : z<4*W) :
    x=r*i+c ∧ W≤z ∧ z+r*m<2*W := by
  have up := restrict_int gm hi
  have zd : r*a=4*W*(r*i+c)+z := by
    rw [za]
    linarith only [fz]
  have eq : x=r*i+c := by
    rcases lt_trichotomy x (r*i+c) with h|h|h
    · have h₁ := Nat.mul_le_mul_left W (Nat.succ_le_of_lt h)
      linarith only [h₁,zd,up,zl,Nat.zero_le (r*m),Nat.zero_le z]
    · exact h
    · have h₁ := Nat.mul_le_mul_left W (Nat.succ_le_of_lt h)
      linarith only [h₁,zd,lo,zl]
  rw [← eq] at zd
  exact ⟨eq,by linarith only [zd,lo],by linarith only [zd,up]⟩

lemma translate_one (x y : ℕ) :
    T (x+2*y)=T x+3^(x%2)*y := by
  have e : x%2=0 ∨ x%2=1 := by omega
  rcases e with e|e <;> simp [T, e, Nat.add_mod] <;> omega

theorem jump_law (n x y : ℕ) :
    T^[n] (x+2^n*y)=T^[n] x+3^(count n x)*y := by
  induction n generalizing x y with
  | zero => simp [count]
  | succ n ih =>
    rw [iterate_succ_apply,iterate_succ_apply,pow_succ]
    rw [show 2^n*2*y=2*(2^n*y) by ring, translate_one,
        show 3^(x%2)*(2^n*y)=2^n*(3^(x%2)*y) by ring,
        ih,count,pow_add]
    ring

lemma farey_coeff {q h P H n k : ℕ} (det : q*H=h*P+1)
    (high : k*P<n*H) (low : n*h≤q*k) :
    ∃ a b : ℕ, 0<a ∧ n=a*q+b*P ∧ k=a*h+b*H := by
  obtain ⟨a,u⟩ := Nat.exists_eq_add_of_le high.le
  obtain ⟨b,v⟩ := Nat.exists_eq_add_of_le low
  refine ⟨a,b,by omega,?_,?_⟩
  · linarith only [congrArg (fun z => z*n) det,congrArg (fun z => z*q) u,
      congrArg (fun z => z*P) v]
  · linarith only [congrArg (fun z => z*k) det,congrArg (fun z => z*h) u,
      congrArg (fun z => z*H) v]

theorem length_floor {q h D W K L P H n x : ℕ} {b : ℕ → ℕ}
    (G : Grid q h D W K L b) (det : q*H=h*P+1)
    (a : ∀ t≤n+L, D≤T^[t] x) (noDrop : x≤T^[n] x)
    (high : count n x*P<n*H) :
    q≤n ∧ h≤count n x := by
  obtain ⟨u,v,hu,c,d⟩ := farey_coeff det high (floor G a noDrop)
  exact ⟨by linarith only [c,Nat.mul_le_mul_right q hu,Nat.zero_le (v*P)],
    by linarith only [d,Nat.mul_le_mul_right h hu,Nat.zero_le (v*H)]⟩

#print axioms crossing
#print axioms jump_law
#print axioms farey_coeff
#print axioms length_floor

/-- The extra strict inequality comes from the positive cycle product
    and the upper rational bound for log 2 / log 3. -/
theorem cycle_bounds {q h D W K L P H n x : ℕ} {b : ℕ → ℕ}
    (G : Grid q h D W K L b) (det : q*H=h*P+1)
    (a : ∀ t, D≤T^[t] x) (loop : T^[n] x=x)
    (high : count n x*P<n*H) :
    n*h≤q*count n x ∧ q≤n ∧ h≤count n x :=
  ⟨lap G a loop, length_floor G det (fun t _ => a t) loop.ge high⟩

#print axioms cycle_bounds

theorem two_grids :
   (217976794617:ℕ)*753110839881=137528045312*1193652440098+1 ∧
   (1411629234715:ℕ)*753110839881=890638885193*1193652440098+1 := by
  decide
#print axioms two_grids

theorem third_grid :
   (2605281674813:Nat)*753110839881=1643749725074*1193652440098+1 := by
  decide
#print axioms third_grid
end Collatz.RotatingCut
