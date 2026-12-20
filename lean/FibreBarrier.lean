import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- The two finite tests are the fields high and low of Grid. -/
namespace Collatz.RotatingCut

def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3*n+1)/2

open Function
set_option Elab.async false
set_option maxHeartbeats 600000

def borrow (h j : ℕ) := if j < h then 1 else 0
def other (q h j : ℕ) := if j < h then q+j-h else j-h

lemma move {h j q : ℕ} (a : j < q) (b : h < q) :
    other q h j < q ∧ other q h j + h = j + q * borrow h j := by
  by_cases k : j < h
  · simp [borrow, other, k]; omega
  · simp [borrow, other, k]; omega

lemma law (x : ℕ) : 4*T x+1=3^(x%2)*(2*x+1) := by
  have e : x%2=0 ∨ x%2=1 := by omega
  rcases e with e|e <;> simp [T, e] <;> omega

def Admissible (q W : ℕ) (b : ℕ → ℕ) (x n : ℕ) : Prop :=
  ∃ j k : ℕ, j<q ∧ n=j+q*k ∧ W*(4*x+1)≤3^k*b j

def count : ℕ → ℕ → ℕ
  | 0, _ => 0
  | p+1, x => x%2 + count p (T x)

structure Grid (q h D W K L : ℕ) (b : ℕ → ℕ) : Prop where
  positive : 0 < D
  scale : 0 < W
  slope : h < q
  band : ∀ j<q, 4*D*W ≤ b j ∧ b j < 12*D*W
  high : ∀ j<q, 3^K*(3^(borrow h j)*b j) + 3^(borrow h j)*W ≤
                  3^K*(2*b (other q h j))
  low : ∀ j<q, ∀ k<K, ∀ x : ℕ, D≤x → W*(4*x+1)≤3^k*b j →
          3^k*b (other q h j)<3^(borrow h j)*W*(2*x+1) →
          ∃ t≤L, T^[t] x < D

lemma extend {r a b W K : ℕ} (H : 3^K*(r*a)+r*W ≤ 3^K*(2*b))
    {x k : ℕ} (t : K≤k) (e : W*(4*x+1)≤3^k*a) :
    r*W*(2*x+1) ≤ 3^k*b := by
  have h : 3^k*(r*a)+r*W ≤ 3^k*(2*b) := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le t
    rw [pow_add]
    have p : 0 < 3^l := Nat.pow_pos (by decide)
    have h₁ := Nat.mul_le_mul_right (3^l) H
    have h₂ := Nat.mul_le_mul_left (r*W) (show 1 ≤ 3^l from p)
    linarith only [h₁,h₂]
  have h₁ := Nat.mul_le_mul_left r e
  linarith only [h,h₁]

variable {q h D W K L : ℕ} {b : ℕ → ℕ}

theorem first (G : Grid q h D W K L b) (x : ℕ) :
    ∃ n, Admissible q W b x n := by
  have hq : 0 < q := Nat.zero_lt_of_lt G.slope
  have hb : 0 < b 0 := lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (by decide : 0<4) G.positive) G.scale) (G.band 0 hq).1
  let k := W*(4*x+1)
  refine ⟨0+q*k,0,k,hq,rfl,?_⟩
  have e := (show k < 2 ^ k from Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by decide : 2≤3) k)
  exact e.trans (Nat.le_mul_of_pos_right (3^k) hb)

theorem one (G : Grid q h D W K L b) {x n : ℕ}
    (a : ∀ t≤L, D≤T^[t] x) (c : D≤T x) (v : Admissible q W b x n) :
    ∃ n', Admissible q W b (T x) n' ∧ n'+h=n+q*(x%2) := by
  obtain ⟨j,k,jq,rfl,low⟩ := v
  obtain ⟨jq',idx⟩ := move jq G.slope
  have H : 3^(borrow h j)*W*(2*x+1) ≤ 3^k*b (other q h j) := by
    rcases Nat.lt_or_ge k K with r|r
    · by_contra ht
      obtain ⟨t,tL,tr⟩ := G.low j jq k r x (a 0 (Nat.zero_le _)) low (Nat.lt_of_not_ge ht)
      exact Nat.not_lt_of_le (a t tL) tr
    · exact extend (G.high j jq) r low
  have E : 3^(borrow h j)*(W*(4*T x+1)) ≤ 3^(k+x%2)*b (other q h j) := by
    rw [law,pow_add]
    linarith only [Nat.mul_le_mul_left (3^(x%2)) H]
  have pr : borrow h j ≤ k+x%2 := by
    by_contra bad
    have y : borrow h j=1 ∧ k+x%2=0 := by
      have y0 : borrow h j ≤ 1 := by unfold borrow; split <;> omega
      omega
    rw [y.1,y.2,pow_one,pow_zero,one_mul] at E
    have r := G.scale
    have k₁ := (G.band _ jq').2
    linarith only [E,k₁,r,Nat.mul_le_mul_left W c]
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le pr
  rw [hu,pow_add,mul_assoc] at E
  have F := Nat.le_of_mul_le_mul_left E (Nat.pow_pos (by decide : 0<3))
  refine ⟨other q h j+q*u,⟨other q h j,u,jq',rfl,F⟩,?_⟩
  linarith only [idx,congrArg (fun z : ℕ => q*z) hu]

theorem many (G : Grid q h D W K L b) {p x n : ℕ}
    (a : ∀ t≤p+L, D≤T^[t] x) (v : Admissible q W b x n) :
    ∃ n', Admissible q W b (T^[p] x) n' ∧ n'+p*h=n+q*count p x := by
  induction p generalizing x n with
  | zero => exact ⟨n,v,by simp [count]⟩
  | succ p ih =>
    obtain ⟨u,hu,idx⟩ := one G (fun t tl => a t (by omega)) (a 1 (by omega)) v
    have aa : ∀ t ≤ p+L, D≤T^[t] (T x) := by
      intro t ht
      rw [← iterate_succ_apply]
      exact a _ (by omega)
    obtain ⟨n',hn,rel⟩ := ih aa hu
    refine ⟨n',by rw [iterate_succ_apply]; exact hn,?_⟩
    rw [count]
    linarith only [idx,rel]

theorem floor (G : Grid q h D W K L b) {p x : ℕ}
    (a : ∀ t≤p+L, D≤T^[t] x) (noDrop : x≤T^[p] x) :
    p*h≤q*count p x := by
  classical
  have r := first G x
  obtain ⟨n,⟨j,k,jq,ni,lo⟩,eq⟩ := many G (p:=p) a (Nat.find_spec r)
  have good : Admissible q W b x n := ⟨j,k,jq,ni,
    le_trans (Nat.mul_le_mul_left W (by omega)) lo⟩
  have last := Nat.find_min' r good
  omega

theorem lap (G : Grid q h D W K L b) {p x : ℕ}
    (a : ∀ t, D≤T^[t] x) (loop : T^[p] x=x) :
    p*h≤q*count p x := by
  exact floor G (fun t _ => a t) loop.ge

#print axioms law
#print axioms extend
#print axioms first
#print axioms one
#print axioms many
#print axioms floor
#print axioms lap
end Collatz.RotatingCut
