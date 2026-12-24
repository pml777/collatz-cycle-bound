import Shifted.Stops
import Shifted.Lattice

/-! Connect the shift by two, inspired by
S. R. Bonam's rule, to P. Levchenko's v1.3 cycle definitions and the
precise sixteen-call certificate tested by the native program. -/
namespace Collatz.Composite.Native
open Function ShiftedStops Ten
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def U : ℕ := 2^54
def D : ℕ := 2^71
def cutoff : ℕ := 11*q8
def bonus : ℕ := 3^11*20000000000

variable {x t n i z : ℕ} {G : ℕ → ℕ}
abbrev toCut (G : ℕ → ℕ) := Ten.target D U q8 h8 G

def Early (g x : ℕ) := ∃ s : ℕ, 1 ≤ s ∧ s ≤ 16 ∧
    2^s*(U*(T^[s] x-2)) ≤ 3^(odds s x)*g

structure Inputs (G : ℕ → ℕ) : Prop where
  start : ∀ x, ∃ z, U*(x-2) ≤ G z
  grow : ∀ z s c, 1 ≤ s → s ≤ 91 → c ≤ s →
    3^c * (G z + s*(if cutoff ≤ z then bonus else 0)) ≤ 2^s * toCut G z s c
  native : ∀ z, z < cutoff → let x := G z / U + 2
             x%2 = 1 → x%3 ≠ 0 → High D 65536 x → Early (G z) x

theorem upper (a : Inputs G) : Room G q8 h8 cutoff U D := by
  intro u s c l p r b
  have g := a.grow u s c p r b
  rw [if_pos l] at g
  have d : 91-c+c=91 := by omega
  have l1 : D3*(G u+s*bonus) ≤ den s c * toCut G u s c := by
    have tmp := Nat.mul_le_mul_left (3^(91-c)) g
    rw [← Nat.mul_assoc,← pow_add,d,← Nat.mul_assoc, Nat.mul_comm (3^(91-c))] at tmp
    exact tmp
  have bm : 20*U ≤ 129*bonus := by decide
  have cmp : 129*G u + 20*s*U ≤ 129*(G u+s*bonus) := by
    rw [Nat.mul_add, Nat.mul_comm 20 s, Nat.mul_assoc s, Nat.mul_left_comm 129 s]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left s bm) _
  have f : D3*(129*G u + 20*s*U) ≤ (129*den s c)*toCut G u s c := by
    apply (Nat.mul_le_mul_left D3 cmp).trans
    rw [Nat.mul_left_comm D3, Nat.mul_assoc 129 (den _ _)]
    exact Nat.mul_le_mul_left _ l1
  unfold toCut Ten.target at f
  split at f
  · exact Or.inl ⟨u+q8*c-s*h8,by omega,f⟩
  · right
    have dpos : 0 < 129*den s c := by unfold den; positivity
    exact f.trans_lt (Nat.mul_lt_mul_of_pos_left (show U*D-1 < U*D by decide) dpos)

theorem low_source (a : Inputs G) (l : z < cutoff) (unit : x%3 ≠ 0)
    (hi : High D 65536 x) (cov : U*(x-2) ≤ G z) : Early (G z) x := by
  have hx : 3 ≤ x := (show 3 ≤ D by decide).trans (hi 0 (by decide))
  have pos : 0 < U := by decide
  by_cases even : x%2=0
  · refine ⟨1,by decide,by decide,?_⟩
    simp only [iterate_one,odds,even,Nat.add_zero,pow_zero,one_mul,pow_one]
    rw [Nat.mul_left_comm]
    have d : 2*(T x-2) ≤ x-2 := by rw [T]; split <;> omega
    exact (Nat.mul_le_mul_left U d).trans cov
  have odd : x%2=1 := by omega
  by_cases test : x = G z / U + 2
  · subst x
    exact a.native z l odd unit hi
  have v := (Nat.le_div_iff_mul_le pos).mpr (show (x-2)*U ≤ G z by rwa [mul_comm])
  have gap := (Nat.le_div_iff_mul_le pos).mp (show x-1 ≤ G z / U by omega)
  refine ⟨1,by decide,by decide,?_⟩
  simp only [iterate_one, odds,odd,Nat.add_zero,pow_one]
  rw [Nat.mul_left_comm]
  have F : 2*(T x-2) = 3*(x-1) := by rw [T]; split <;> omega
  rw [F,Nat.mul_left_comm,Nat.mul_comm U]
  exact Nat.mul_le_mul_left _ gap

theorem path_iter {y b : ℕ → ℕ} (p : Path y b) (s : ℕ) :
    y s = T^[s] (y 0) ∧ b s = b 0 + odds s (y 0) := by
  induction s with
  | zero => simp [odds]
  | succ s ih =>
    rw [p.go,p.add,ih.1,ih.2,iterate_succ_apply',odds_cat]
    simp [step,T,odds, Nat.add_assoc]

theorem lower (a : Inputs G) : Low G q8 h8 cutoff U D := by
  intro y b p unit u l cov
  by_cases done : ∃ s, s ≤ 65536 ∧ y s < D+2
  · exact Or.inl done
  right
  push_neg at done
  have hi : High D 65536 (y 0) := by
    intro i le
    rw [← (path_iter p i).1]
    specialize done i le
    omega
  obtain ⟨s,w,e,r⟩ := low_source a l unit hi cov
  have eq : rate b 0 s = odds s (y 0) := by
    unfold rate
    rw [zero_add,(path_iter p s).2]
    omega
  have h1 := a.grow u s _ w (by omega) (odds_le s (y 0))
  rw [if_neg (Nat.not_le.mpr l),mul_zero,add_zero] at h1
  have h2 := Nat.le_of_mul_le_mul_left (r.trans h1) (show 0<2^s by positivity)
  rw [← (path_iter p s).1,← eq] at h2
  unfold toCut Ten.target at h2
  split at h2
  · refine ⟨s,u+q8*rate b 0 s-s*h8,w,by omega,by omega,?_⟩
    simp only [covered,zero_add]
    exact h2
  · have d := done s (by omega)
    have := Nat.mul_le_mul_left U (show D ≤ y s - 2 by omega)
    have : 0 < U*D := by decide
    omega

theorem row8_native (a : Inputs G) (checked : Below D)
    (ret : T^[t] x = x) (pos : 0 < t) (big : 2 < x) :
    18340740190704 ≤ t ∧ 11571718688839 ≤ odds t x ∧ 29912458879543 ≤ t+odds t x := by
  have cl := clears ret pos (show 0 < D by decide)
    (fun i r => high_of_below checked ret pos big t i r.le)
  have path : Path (fun i => T^[i] x) (fun i => odds i x) := by
    constructor
    · intro i
      rw [iterate_succ_apply']
      rfl
    · intro i
      rw [odds_cat]
      simp [odds]
  have cyc : ∀ i, odds (i+t) x = odds i x + odds t x := by
    intro i
    rw [add_comm,odds_cat,ret,add_comm]
  have fl (i : ℕ) : D+2 ≤ T^[i] x := by
    obtain ⟨d,u⟩ := cl i
    have n := (cl (i+1)).1
    rw [iterate_succ_apply'] at n
    by_cases zero : T^[i] x = D
    · rw [zero] at n
      exact False.elim ((by decide : ¬ D ≤ T D) n)
    by_cases one : T^[i] x = D+1
    · rw [one] at u
      exact False.elim (u (by decide))
    omega
  have side : odds t x * P8 < t * H8 := by
    by_cases k : odds t x = 0
    · rw [k,zero_mul]
      exact Nat.mul_pos pos (by decide)
    exact strict_det parent8 (return_sign ret pos) k
  exact ShiftedStops.row8 path rfl pos cyc fl (fun i => (cl i).2) side
    (a.start x) (upper a) (lower a)

#print axioms row8_native
end Collatz.Composite.Native
