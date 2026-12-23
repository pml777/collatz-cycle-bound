import Joined.Orbit
import Joined.Transfer

/-! Projection of the new schedule onto its two coordinate systems. -/

namespace Collatz.Composite
noncomputable section
set_option autoImplicit false

open Function

variable {x t k q h p r a g j R m ℓ D W K L : ℕ}
variable {b : ℕ → ℕ}
variable {n u i y z U v w a' : ℕ}
variable {C' A M : ℕ → ℕ} {S : ℕ → ℕ → Prop} {R' : ℕ → ℕ → ℕ → Prop}

def proj (q n a i : ℕ) := q * ang n a i / n

theorem proj_bound (qp : 0 < q) (np : 0 < n) (a i : ℕ) :
    proj q n a i < q := by
  apply (Nat.div_lt_iff_lt_mul np).mpr
  exact Nat.mul_lt_mul_of_pos_left (ang_range np a i) qp

theorem proj_balance (det : q*a = n*h + 1) (ip : 0 < i) (hi : i ≤ n) :
    proj q n a i + 1 + i*h = q*revs n a i := by
  have np := ip.trans_le hi
  have r := Nat.div_add_mod (q*ang n a i) n
  have v := Nat.mod_lt (q*ang n a i) np
  have eq : q * ang n a i + i + n*(i*h) = n*(q*revs n a i) := by
    calc
      _ = q*ang n a i + i*(n*h+1) := by ring
      _ = q*(ang n a i + i*a) := by rw [← det];ring
      _ = _ := by rw [ang_eq np];ring
  have s (x y z : ℕ) (u : n*x+z = n*y) (z1 : 0 < z) (z2 : z < n+n) :
      x+1 = y := by
    by_contra! h
    rcases lt_or_ge x y with p|p
    · have l := Nat.mul_le_mul_left n (show x+2 ≤ y by omega)
      rw [mul_add,mul_two] at l
      omega
    · have := Nat.mul_le_mul_left n p
      omega
  rw [add_right_comm]
  unfold proj
  apply s _ _ (q*ang n a i%n + i) _ (by omega) (by omega)
  rw [mul_add]
  omega

theorem proj_last (q n a : ℕ) : proj q n a n = 0 := by
  simp [proj,ang_last]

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

theorem proj_step (hh : h < q) (an : a < n)
    (det : q*a = n*h + 1) (ip : 0 < i) (hi : i < n) :
    proj q n a (i+1) = dest q h (proj q n a i) ∧
    revs n a (i+1) - revs n a i = wrap h (proj q n a i) := by
  have qp : 0 < q := by omega
  have np : 0 < n := by omega
  have b := proj_bound qp np a (i+1)
  have c := proj_bound qp np a i
  have s := proj_balance det ip hi.le
  have t := proj_balance det (Nat.zero_lt_succ i) hi
  rw [Nat.succ_mul, (ang_shift an i).2, mul_add q (revs n a i)] at t
  rw [(ang_shift an i).2,Nat.add_sub_cancel_left]
  change proj q n a (i+1) + 1 + (i*h+h) = q*revs n a i + q*wrap a (ang n a i) at t
  unfold dest wrap at *
  split at t <;> rename_i z <;> simp only [z, if_true, if_false,mul_one,mul_zero] at * <;>
    split <;> simp only [mul_zero,mul_one,and_true] <;> omega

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

theorem proj_prefix (det : q*a = n*h + 1) (ip : 0 < i)
    (hi : i < q) (in' : i ≤ n) :
    proj q n a i + 1 = ang q h i ∧ revs n a i = revs q h i := by
  have qp : 0 < q := by omega
  have np : 0 < n := by omega
  have f := proj_balance det ip in'
  have l : proj q n a i + 1 < q := by
    have u := proj_bound qp np a i
    by_contra! h'
    have v : proj q n a i + 1 = q := by omega
    rw [v] at f
    have x : q ∣ i*h := (Nat.dvd_add_right (dvd_refl q)).mp ⟨_,f⟩
    have z : q ∣ n*(i*h)+i :=
      ⟨i*a,by rw [show q*(i*a)=i*(q*a) by ring,det];ring⟩
    have b := Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_right (Nat.dvd_mul_left_of_dvd x n)).mp z) hi
    omega
  have g := ang_eq qp h i
  have y := ang_range qp h i
  rcases lt_trichotomy (revs n a i) (revs q h i) with u|u|u
  · have d := Nat.mul_le_mul_left q (show revs n a i+1 ≤ revs q h i from u)
    rw [mul_add,mul_one] at d
    omega
  · rw [u] at f
    exact ⟨by omega,u⟩
  · have d := Nat.mul_le_mul_left q (show revs q h i+1 ≤ revs n a i from u)
    rw [mul_add,mul_one] at d
    omega

theorem revs_prefix (det : q*a = n*h + 1) (hi : i < q) (in' : i ≤ n) :
    revs n a i = revs q h i := by
  rcases Nat.eq_zero_or_pos i with rfl|u
  · rw [revs_zero,revs_zero]
  · exact (proj_prefix det u hi in').2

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

def LocalTest (D W L g c d : ℕ) : Prop :=
  ∀ ℓ x, High D L x → W * X x ≤ 3^ℓ * c → g * W * (2*x+1) ≤ 3^ℓ * d

theorem single_shifted (e : LocalTest D W L (3^a) (b i) (b (i+1)))
    (band : b (i+1) < 3*(4*D*W)) :
    Pass D 1 a (Old W b i) (Old W b (i+1)) := by
  intro x ℓ c f
  have v := Nat.mul_le_mul_right (3^(x%2)) (e ℓ x (c.stays L) f)
  have g : 3^a*(W*X (T x)) ≤ 3^(ℓ+x%2) * b (i+1) := by
    rw [exact_step,pow_add]
    convert v using 1 <;> ring
  have s : a ≤ ℓ + x%2 := by
    by_contra! h
    have d : 4*D*W ≤ W*X (T x) := by
      rw [mul_comm (4*D)]
      have y : D ≤ T x := (c 1).1
      exact Nat.mul_le_mul_left W (by unfold X;omega)
    have z := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) h) d
    rw [pow_succ, mul_assoc (3^(ℓ+x%2))] at z
    have l := Nat.mul_lt_mul_of_pos_left band (by positivity : 0 < 3^(ℓ+x%2))
    exact Nat.not_le_of_lt l (z.trans g)
  refine ⟨ℓ+x%2-a,by simp only [odds,add_zero];omega,?_⟩
  change W*X (T x) ≤ 3^(ℓ+x%2-a) * b (i+1)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3^a)
  rw [← mul_assoc _ _ (b _),← pow_add,Nat.add_sub_of_le s]
  exact g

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

def New (U c x ℓ : ℕ) := U*x ≤ 3^ℓ*c

def ForwardTest (D U K L c m : ℕ) : Prop :=
  ∀ ℓ < K, ∀ x ≥ D, ∀ f < U, 3^ℓ*c = U*x + f →
    (x % 6 = 1 ∨ x % 6 = 5) → 3*(f+3^ℓ*m) < U → Drops D L x

theorem raw_crossing (e : New U c x ℓ)
    (miss : 3^(x%2)* (3^ℓ*(c+m)) < 2*U*T x) :
    x%2=1 ∧ ∃ f < U, 3^ℓ*c = U*x+f ∧ 3*(f+3^ℓ*m) < U := by
  obtain ⟨f,eq⟩ := Nat.exists_eq_add_of_le (show U*x ≤ 3^ℓ*c from e)
  rw [mul_add (3^ℓ),eq] at miss
  rcases Nat.mod_two_eq_zero_or_one x with ev|od
  · have t : 2*U*T x = U*x := by
      rw [mul_comm 2 U, mul_assoc]
      exact congrArg (U * ·) (show 2*T x = x by unfold T;rw [if_pos ev];omega)
    rw [ev,pow_zero,one_mul,t] at miss
    omega
  · have t : 2*U*T x = 3*(U*x)+U := by
      have u : 2*T x = 3*x+1 := by unfold T;rw [if_neg (by omega)];omega
      rw [mul_comm 2 U, mul_assoc,u]
      ring
    rw [od,pow_one,t] at miss
    exact ⟨od,f,by omega,eq,by omega⟩

theorem protect (s : ForwardTest D U K L c m) (large : U ≤ 3^(K+1)*m)
    (g : Clear D x) (e : New U c x ℓ) :
    2*U*T x ≤ 3^(x%2)*(3^ℓ*(c+m)) := by
  by_contra! h
  obtain ⟨o,f,hf,eq,b⟩ := raw_crossing e h
  have k : ℓ < K := by
    by_contra! hh
    have := Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide : 0 < 3) hh)
    rw [pow_succ', mul_assoc] at large
    omega
  have u : x % 3 ≠ 0 := (g 0).2
  obtain ⟨i,hi,lt⟩ := s ℓ k x (g 0).1 f hf eq (by omega) b
  exact Nat.not_lt_of_le ((g.stays L) i hi) lt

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

theorem New.level (e : 3^a * (U*x) ≤ 3^ℓ * c) (dx : D ≤ x) (bd : c < 3*D*U) :
    a ≤ ℓ ∧ New U c x (ℓ-a) := by
  have v : a ≤ ℓ := by
    by_contra! h
    have e' : D*U ≤ U*x := by rw [mul_comm D]; exact Nat.mul_le_mul_left U dx
    have z := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) h) e'
    rw [pow_succ, mul_assoc (3^ℓ),←mul_assoc 3] at z
    have l := Nat.mul_lt_mul_of_pos_left bd (by positivity : 0 < 3^ℓ)
    exact Nat.not_le_of_lt l (z.trans e)
  refine ⟨v,Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 3^a)⟩
  rw [← mul_assoc _ _ c,←pow_add,Nat.add_sub_of_le v]
  exact e

theorem New.leg (s : ForwardTest D U K L c m) (large : U ≤ 3^(K+1)*m)
    (link : 3^a*(c+m) ≤ 2*d) (bd : d < 3*D*U) :
    Pass D 1 a (New U c) (New U d) := by
  intro x ℓ g e
  have p := protect s large g e
  have l : 3^a*(U*T x) ≤ 3^(ℓ+x%2)*d := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    calc
      _ = 3^a*(2*U*T x) := by ring
      _ ≤ 3^a*(3^(x%2)*(3^ℓ*(c+m))) := Nat.mul_le_mul_left _ p
      _ = 3^(ℓ+x%2)*(3^a*(c+m)) := by rw [pow_add];ring
      _ ≤ 3^(ℓ+x%2)*(2*d) := Nat.mul_le_mul_left _ link
      _ = _ := by ring
  obtain ⟨h,next⟩ := New.level l (g 1).1 bd
  refine ⟨_,?_,next⟩
  simp only [odds,add_zero]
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
variable {c d f y' r' : ℕ}

theorem handoff (old : b 0 = 4*D*W) (wp : 0 < W) (new : c = D*U) :
    Pass D 0 0 (Old W b 0) (New U c) := by
  apply Pass.change
  intro x ℓ _ e
  unfold Old X at e
  rw [old, ← mul_assoc, mul_comm _ W] at e
  have v := Nat.le_of_mul_le_mul_left e wp
  rw [← mul_assoc, mul_comm (3^ℓ) 4, mul_assoc] at v
  unfold New
  rw [new,←mul_assoc,mul_comm _ U]
  exact Nat.mul_le_mul_left U (by omega)

theorem handback (reach : 4*W*c + W*U ≤ U * b r) (up : 0 < U) :
    Pass D 0 0 (New U c) (Old W b r) := by
  apply Pass.change
  intro x ℓ _ e
  unfold New at e
  unfold Old X
  apply Nat.le_of_mul_le_mul_left _ up
  calc
    _ = 4*W*(U*x)+W*U := by ring
    _ ≤ 4*W*(3^ℓ*c)+3^ℓ*(W*U) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ e) (Nat.le_mul_of_pos_left _ (by positivity))
    _ = 3^ℓ*(4*W*c+W*U) := by ring
    _ ≤ 3^ℓ*(U*b r) := Nat.mul_le_mul_left _ reach
    _ = _ := by ring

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

def mixed (n m U W : ℕ) (C' b : ℕ → ℕ) (i : ℕ) :=
  if i < m then New U (C' i) else if i = n then New U (C' 0) else Old W b i

structure PrintedList (D n m U W K L R : ℕ) (A C' M b : ℕ → ℕ) : Prop where
  dp : 0 < D
  up : 0 < U
  wp : 0 < W
  mp : 0 < m
  mn : m < n
  first : C' 0 = D*U
  stop : b n = 4*D*W
  band : ∀ i < m, C' (i+1) < 3*D*U
  link : ∀ i < m, 3^(A (i+1)-A i) * (C' i + M i) ≤ 2*C' (i+1)
  large : ∀ i < m, U ≤ 3^(K+1)*M i
  check : ∀ i < m, ForwardTest D U K L (C' i) (M i)
  joint : 4*W*C' m + W*U ≤ U * b m
  room : ∀ i, m ≤ i → i < n → b (i+1) < 3*(4*D*W)
  localcheck : ∀ i, m ≤ i → i < n →
    LocalTest D W R (3^(A (i+1)-A i)) (b i) (b (i+1))

theorem PrintedList.raw (s : PrintedList D n m U W K L R A C' M b)
    (hi : i < m) :
    Pass D 1 (A (i+1)-A i) (mixed n m U W C' b i) (mixed n m U W C' b (i+1)) := by
  have v := New.leg (s.check i hi) (s.large i hi) (s.link i hi) (s.band i hi)
  rw [mixed,if_pos hi,mixed]
  rcases Nat.lt_or_eq_of_le hi with k|k
  · rw [if_pos k]
    exact v
  · have l := s.mn
    rw [if_neg (by omega : ¬ i+1 < m),if_neg (by omega : i+1 ≠ n)]
    have r := handback (D:=D) s.joint s.up
    rw [← k] at r
    exact v.cat r

theorem PrintedList.shifted (s : PrintedList D n m U W K L R A C' M b)
    (l : m ≤ i) (hi : i < n) :
    Pass D 1 (A (i+1)-A i) (mixed n m U W C' b i) (mixed n m U W C' b (i+1)) := by
  have v := single_shifted (s.localcheck i l hi) (s.room i l hi)
  rw [mixed,if_neg (not_lt.mpr l),if_neg hi.ne,mixed,if_neg (by omega : ¬ i+1 < m)]
  rcases Nat.lt_or_eq_of_le hi with k|k
  · rw [if_neg k.ne]
    exact v
  · rw [if_pos k]
    have r : Pass D 0 0 (Old W b n) (New U (C' 0)) :=
      handoff (b:=fun _ => b n) s.stop s.wp s.first
    rw [← k] at r
    exact v.cat r

theorem PrintedList.tour (s : PrintedList D n m U W K L R A C' M b)
    (start : A 0 = 0) (rise : ∀ i < n, A i ≤ A (i+1)) :
    Tour D n (A n) A (mixed n m U W C' b) := by
  refine ⟨start,rfl,?_,?_,rise,?_⟩
  · rw [mixed,if_neg (not_lt.mpr s.mn.le),if_pos rfl,mixed,if_pos s.mp]
  · intro x
    rw [mixed,if_pos s.mp]
    have cp : 0 < C' 0 := s.first.symm ▸ Nat.mul_pos s.dp s.up
    exact ⟨U*x,(Nat.lt_pow_self (n:=U*x) (a:=3) (by decide)).le.trans
      (Nat.le_mul_of_pos_right _ cp)⟩
  intro i hi
  rcases Nat.lt_or_ge i m with v|v
  · exact s.raw v
  · exact s.shifted v hi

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

structure Segment (D U K L m q h : ℕ) (C' M : ℕ → ℕ) : Prop where
  up : 0 < U
  first : C' 0 = D*U
  band : ∀ i < m, C' (i+1) < 3*D*U
  link : ∀ i < m, gate h (ang q h i) * (C' i+M i) ≤ 2*C' (i+1)
  large : ∀ i < m, U ≤ 3^(K+1)*M i
  check : ∀ i < m, ForwardTest D U K L (C' i) (M i)

theorem Segment.make (s : Segment D U K L m q h C' M)
    (fr : Frame D W q b) (test : Safe D W q h R b) (hh : h < q)
    (an : a < n) (det : q*a = n*h + 1)
    (mp : 0 < m) (mq : m < q) (mn : m < n)
    (first : b 0 = 4*D*W) (seam : 4*W*C' m + W*U ≤ U * b (proj q n a m)) :
    PrintedList D n m U W K L R (revs n a) C' M (fun i => b (proj q n a i)) := by
  have qp : 0 < q := by omega
  have np : 0 < n := by omega
  refine ⟨fr.dp,s.up,fr.wp,mp,mn,s.first,?_,s.band,?_,s.large,s.check,seam,?_,?_⟩
  · rw [proj_last,first]
  · intro i hi
    rw [revs_prefix det (show i+1 < q by omega) (by omega),
        revs_prefix det (show i < q by omega) (by omega),
        (ang_shift hh i).2, Nat.add_sub_cancel_left]
    exact s.link i hi
  · intro i _ _
    exact (fr.band _ (proj_bound qp np a (i+1))).2
  · intro i im h'
    obtain ⟨e,z⟩ := proj_step hh an det (lt_of_lt_of_le mp im) h'
    rw [e,z]
    exact test (proj q n a i) (proj_bound qp np a i)

theorem Segment.turn (s : Segment D U K L m q h C' M)
    (fr : Frame D W q b) (test : Safe D W q h R b) (hh : h < q)
    (an : a < n) (det : q*a = n*h + 1)
    (mp : 0 < m) (mq : m < q) (mn : m < n)
    (first : b 0 = 4*D*W) (seam : 4*W*C' m + W*U ≤ U * b (proj q n a m))
    (ret : T^[t] x = x) (pos : 0 < t) (all : ∀ i < t, D ≤ T^[i] x) :
    t*a ≤ n*odds t x := by
  have v := s.make fr test hh an det mp mq mn first seam
  have r := v.tour (revs_zero ..) (fun i _ => revs_mono an i)
  rw [revs_last (by omega : 0 < n)] at r
  exact r.turn ret pos fr.dp all

end
end Collatz.Composite
