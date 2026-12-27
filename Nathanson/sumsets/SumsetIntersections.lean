import Std

/-!
# Persistent sumsets with a prescribed intersection in ℤ

This file addresses the additive integer case of Melvyn B. Nathanson,
*Problems and results on intersections of product sets and sumsets in
semigroups*, arXiv:2604.04781v3, Problem 6. It also treats implications
between orders for prescribed finite intersections, as in Problem 4 of
arXiv:2512.23574v3.

Main declarations:

* `finite_intersection_iff` identifies exactly the spectra with some
  nonempty finite intersection: those containing 1 and finite or cofinite.
* `local_realization` characterizes the entire table of persistent sumsets.
* `arbitrary_core` characterizes the attainable spectra for a prescribed C.
* `realization` reduces the test to addition when each row is finite.
* `finite_classification` gives a finite test for every nonempty finite C.
* `empty_classification` characterizes the case C = ∅.
* `implication_test` and `downward_test` treat implications between orders.

Integer sets are predicates. The order h is positive in the spectrum.
Auxiliary order 0 has the usual empty sum. Sequences are indexed from 0.
There are no dependencies outside the Lean standard library.
-/

set_option autoImplicit false

namespace SumIntersections


/-! ## Ordinary sums and persistent sums -/
section

abbrev Family := Int → Prop
abbrev Gen := Nat → Int → Prop

def Fold (P : Family) (h : Nat) (x : Int) : Prop :=
  ∃ L : List Int, L.length = h ∧ (∀ a ∈ L, P a) ∧ L.sum = x

theorem Fold.mono {P Q : Family} {h : Nat} {x : Int} (r : Fold P h x)
    (incl : ∀ a, P a → Q a) : Fold Q h x := by
  obtain ⟨L, hL, mL, sL⟩ := r
  exact ⟨L, hL, fun a ha => incl a (mL a ha), sL⟩

/-! We now fix all the desired sets of persistent sums at once.  The
    condition of bounded fibers just says each individual set is finite:
    each lies in an interval of integers, allowed to depend on its order. -/

def Bounded (P : Family) : Prop := ∃ B : Nat, ∀ z, P z → z.natAbs ≤ B
def LocalFinite (T : Gen) : Prop := ∀ k, Bounded (T k)

structure Compatible (T : Gen) : Prop where
  base : ∀ z, T 0 z ↔ z = 0
  plus : ∀ i j x y, T i x → T j y → T (i+j) (x+y)

/-- Strictly decreasing sequence indexed from zero. -/
def Strict (A : Nat → Family) : Prop :=
  ∀ q, (∀ z, A (q+1) z → A q z) ∧ (∃ z, A q z ∧ ¬ A (q+1) z)

def Core (A : Nat → Family) : Family := fun z => ∀ q, A q z

def Persist (A : Nat → Family) : Gen := fun h z => ∀ q, Fold (A q) h z

variable {T : Gen} {A : Nat → Family} {q n m h k : Nat} {x y : Int}
  {P : Family}

theorem Fold.zero (P : Family) : Fold P 0 0 := ⟨[], rfl, by simp, rfl⟩

theorem Fold.zero_iff : Fold P 0 x ↔ x = 0 := by
  constructor
  · rintro ⟨L, e, _, h⟩
    have := List.eq_nil_of_length_eq_zero e
    subst L
    exact h.symm
  · intro e
    rw [e]
    exact Fold.zero P

theorem Fold.one : Fold P 1 x ↔ P x := by
  constructor
  · rintro ⟨L, e, p, h⟩
    cases L with
    | nil => simp at e
    | cons a L =>
      have e' : L = [] := List.eq_nil_of_length_eq_zero (by simpa using e)
      subst L
      simp at h
      subst a
      exact p x (by simp)
  · intro a
    exact ⟨[x], rfl, by simpa, by simp⟩

theorem Fold.add (a : Fold P h x) (b : Fold P k y) : Fold P (h+k) (x+y) := by
  obtain ⟨L, rfl, p, rfl⟩ := a
  obtain ⟨R, rfl, q, rfl⟩ := b
  exact ⟨L++R, List.length_append,
    fun z e => (List.mem_append.mp e).elim (p z) (q z), List.sum_append⟩

theorem Persist.one : Persist A 1 x ↔ Core A x :=
  ⟨fun r i => Fold.one.mp (r i), fun a i => Fold.one.mpr (a i)⟩

theorem Persist.compatible (A : Nat → Family) : Compatible (Persist A) := by
  refine ⟨fun z => ⟨fun r => Fold.zero_iff.mp (r 0),
    fun hz _ => Fold.zero_iff.mpr hz⟩, ?_⟩
  intro i j x y a b q
  exact (a q).add (b q)

/-! The spectral problem with a prescribed finite integer core. -/

/-- Equality of the two h-fold sumsets when the intersection is C. -/
def EqualAt (C : Family) (A : Nat → Family) (h : Nat) : Prop :=
  ∀ z, Persist A h z ↔ Fold C h z

def HasCore (A : Nat → Family) (C : Family) : Prop :=
  ∀ z, Core A z ↔ C z

def Achieves (C : Family) (X : Nat → Prop) : Prop :=
  ∃ A, Strict A ∧ HasCore A C ∧ ∀ h, 0 < h → (X h ↔ EqualAt C A h)

variable {T G : Gen} {A : Nat → Family} {C : Family} {X : Nat → Prop}
  {q n m h k : Nat} {x y : Int} {u : Nat → Int}

theorem HasCore.one (a : HasCore A C) : EqualAt C A 1 := by
  intro z
  exact Persist.one.trans ((a z).trans Fold.one.symm)

theorem HasCore.incl (a : HasCore A C) (r : Fold C h x) : Persist A h x :=
  fun i => r.mono (fun z e => (a z).mpr e i)

theorem HasCore.witness (a : HasCore A C) (bad : ¬ EqualAt C A h) :
    ∃ z, Persist A h z ∧ ¬ Fold C h z := by
  apply Classical.byContradiction
  intro no
  apply bad
  intro z
  exact ⟨fun r => Classical.byContradiction (fun f => no ⟨z,r,f⟩), a.incl⟩

end


/-! ## Weighted representations -/
section

/-- `Rep g h x p` uses p atoms, with total weight h and total value x. -/
inductive Rep (g : Gen) : Nat → Int → Nat → Prop where
  | nil : Rep g 0 0 0
  | cons {k y h x p} : 0 < k → g k y → Rep g h x p → Rep g (k+h) (y+x) (p+1)

def Reach (g : Gen) (h : Nat) (x : Int) : Prop := ∃ p, Rep g h x p

variable {g f : Gen} {h p k t : Nat} {x y : Int}

theorem Rep.single (hk : 0 < k) (a : g k y) : Rep g k y 1 := by
  simpa using Rep.cons hk a Rep.nil

theorem Rep.count_le (r : Rep g h x p) : p ≤ h := by
  induction r <;> omega

theorem Rep.isNil (r : Rep g h x p) (hp : p = 0) : h = 0 ∧ x = 0 := by
  cases r with
  | nil => exact ⟨rfl, rfl⟩
  | cons => omega

theorem Rep.isSingle (r : Rep g h x p) (hp : p = 1) : g h x := by
  cases r with
  | nil => omega
  | cons hpos a rest =>
    obtain ⟨he, xe⟩ := rest.isNil (by omega)
    simpa [he, xe] using a

/-- Each atom has weight at most h-p+1. -/
theorem Rep.restrict (r : Rep g h x p)
    (sub : ∀ k y, k+p ≤ h+1 → g k y → f k y) : Rep f h x p := by
  induction r with
  | nil => exact .nil
  | cons hk a rest ih =>
    have := rest.count_le
    exact .cons hk (sub _ _ (by omega) a) (ih (fun u v b e => sub u v (by omega) e))

theorem Rep.mono (r : Rep g h x p) (sub : ∀ k y, g k y → f k y) : Rep f h x p :=
  r.restrict (fun k y _ a => sub k y a)

theorem Rep.join (a : Rep g h x p) (b : Rep g k y t) : Rep g (h+k) (x+y) (p+t) := by
  induction a with
  | nil => simpa
  | cons hk e _ ih =>
    simpa only [Nat.add_assoc, Int.add_assoc, Nat.add_right_comm _ 1 t] using Rep.cons hk e ih

theorem Rep.abs_le (r : Rep g h x p) {B : Nat}
    (bound : ∀ k y, g k y → y.natAbs ≤ B) : x.natAbs ≤ p*B := by
  induction r with
  | nil => simp
  | @cons k y _ x p _ a _ ih =>
    have := bound k y a
    have := Int.natAbs_add_le y x
    rw [Nat.succ_mul]
    omega

theorem Fold.rep {P : Family} (r : Fold P h x)
    (sub : ∀ y, P y → g 1 y) : Rep g h x h := by
  obtain ⟨L, rfl, mL, rfl⟩ := r
  induction L with
  | nil => exact .nil
  | cons y L ih =>
    obtain ⟨hy, hL⟩ := List.forall_mem_cons.mp mL
    simpa [Nat.add_comm] using Rep.cons (by decide : 0 < 1) (sub y hy) (ih hL)

variable {C : Family} {B : Nat}

theorem Fold.abs_le (r : Fold C h x) (cap : ∀ z, C z → z.natAbs ≤ B) :
    x.natAbs ≤ h*B := by
  have a := r.rep (g := fun _ z => C z) (fun _ e => e)
  exact a.abs_le (fun _ => cap)

end


/-! ## Finite windows and a fair schedule -/
section

variable {T : Gen} {k h n m : Nat} {x y : Int}

theorem LocalFinite.prefix (b : LocalFinite T) (n : Nat) :
    ∃ B, ∀ k z, k ≤ n → T k z → z.natAbs ≤ B := by
  induction n with
  | zero =>
    obtain ⟨B, cap⟩ := b 0
    refine ⟨B, fun k z hk => ?_⟩
    rw [show k = 0 by omega]
    exact cap z
  | succ n ih =>
    obtain ⟨B, cap⟩ := ih
    obtain ⟨C, b'⟩ := b (n+1)
    refine ⟨B+C, ?_⟩
    intro k z hk e
    by_cases h : k ≤ n
    · have := cap k z h e
      omega
    · have hk' : k = n+1 := by omega
      subst k
      have := b' z e
      omega

/-! Fair scheduling of every request (order, value). -/
def code (a b : Nat) := (a+b)*(a+b)+a

theorem code_lt {a b c d : Nat} (lt : a+b < c+d) : code a b < code c d := by
  have m := Nat.mul_le_mul lt lt
  rw [Nat.succ_mul, Nat.mul_succ] at m
  unfold code
  omega

theorem code_inj {a b c d : Nat} (e : code a b = code c d) : a = c ∧ b = d := by
  have h : a+b = c+d := by
    have h₁ : ¬ a+b < c+d := fun u => (Nat.ne_of_lt (code_lt u)) e
    have h₂ : ¬ c+d < a+b := fun u => (Nat.ne_of_lt (code_lt u)) e.symm
    omega
  unfold code at e
  rw [h] at e
  omega

theorem code_ge (a b : Nat) : a+b ≤ code a b := by
  unfold code
  by_cases p : 0 < a+b
  · have := Nat.le_mul_of_pos_right (a+b) p
    omega
  · omega

def Request (T : Gen) (n h : Nat) (x : Int) : Prop :=
  2 ≤ h ∧ h ≤ n ∧ T h x ∧
    ∃ a b c : Nat, x = (a:Int)-b ∧ n = code (code h a) (code b c)

theorem Request.unique (r : Request T n h x) (s : Request T n k y) : h = k ∧ x = y := by
  obtain ⟨_, _, _, a, b, c, e, w⟩ := r
  obtain ⟨_, _, _, a', b', c', f, w'⟩ := s
  obtain ⟨u,v⟩ := code_inj (w.symm.trans w')
  obtain ⟨e₁,e₂⟩ := code_inj u
  obtain ⟨e₃,_⟩ := code_inj v
  exact ⟨e₁, by omega⟩

theorem requests (q : Nat) (bh : 2 ≤ h) (tx : T h x) :
    ∃ n, q ≤ n ∧ Request T n h x := by
  let a := x.toNat
  let b := (-x).toNat
  let n := code (code h a) (code b q)
  have j := code_ge h a
  have k := code_ge b q
  have l := code_ge (code h a) (code b q)
  refine ⟨n, by unfold n; omega, bh, by unfold n; omega, tx, a, b, q, ?_, rfl⟩
  unfold a b
  omega

end


/-! ## Necessity of the local condition -/
section

/-!
  A local test for arbitrary integer intersections, including infinite
  ones.  A packet consists of a single list of summands and one additional
  integer outside T 1.  There is no compatibility requirement between the
  packets chosen for different tests.
-/

def Decreasing (A : Nat → Family) : Prop :=
  ∀ q z, A (q+1) z → A q z

def Asymptotic (A : Nat → Family) : Prop :=
  Decreasing A ∧ ∀ q, ∃ i, q ≤ i ∧ ∃ z, A i z ∧ ¬ A (i+1) z

def Packet (L : List Int) (v z : Int) : Prop := z = v ∨ z ∈ L

def Preserves (T : Gen) (N : Nat) (P : Family) : Prop :=
  ∀ r s x y, r+s ≤ N → (x+y).natAbs ≤ N →
    Fold P r x → T s y → T (r+s) (x+y)

structure LocalRule (T : Gen) : Prop where
  base : ∀ z, T 0 z ↔ z = 0
  sample : ∀ (N h : Nat) (z : Int), T h z →
    ∃ (L : List Int) (v : Int), L.length = h ∧ L.sum = z ∧
      ¬ T 1 v ∧ Preserves T N (Packet L v)

variable {T : Gen} {A : Nat → Family} {C : Family} {X : Nat → Prop}
  {h n q k : Nat} {x y : Int}

theorem Strict.asymptotic (a : Strict A) : Asymptotic A :=
  ⟨fun q => (a q).1, fun q => ⟨q,Nat.le_refl _,(a q).2⟩⟩

theorem Decreasing.later (a : Decreasing A) (le : q ≤ n) : ∀ z, A n z → A q z := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  induction j with
  | zero => exact fun _ => id
  | succ j ih => exact fun z e => ih (by omega) z (a _ z e)

theorem eventually_all (R : Nat → Nat → Prop)
    (later : ∀ i j k, j ≤ k → R i j → R i k)
    (every : ∀ i, ∃ j, R i j) (N : Nat) :
    ∃ j, ∀ i, i ≤ N → R i j := by
  induction N with
  | zero =>
    obtain ⟨j,e⟩ := every 0
    exact ⟨j,fun i le => by rw [show i = 0 by omega]; exact e⟩
  | succ n ih =>
    obtain ⟨j,p⟩ := ih
    obtain ⟨k,r⟩ := every (n+1)
    refine ⟨j+k,?_⟩
    intro i le
    by_cases eq : i = n+1
    · subst i
      exact later _ k _ (by omega) r
    · exact later _ j _ (by omega) (p i (by omega))

theorem late_agreement (a : Decreasing A)
    (eq : ∀ h z, Persist A h z ↔ T h z) (N : Nat) :
    ∃ q, ∀ h z, h ≤ N → z.natAbs ≤ N → Fold (A q) h z → T h z := by
  let good := fun h q => ∀ z : Int, z.natAbs ≤ N → Fold (A q) h z → T h z
  have all : ∀ h, ∃ q, good h q := by
    intro h
    let R := fun (i q : Nat) => Fold (A q) h (i-(N:Int)) → T h (i-(N:Int))
    have step : ∀ i j k, j ≤ k → R i j → R i k :=
      fun _ _ _ le ok r => ok (r.mono (a.later le))
    have each : ∀ i, ∃ q, R i q := by
      intro i
      by_cases tx : T h (i-(N:Int))
      · exact ⟨0,fun _ => tx⟩
      · apply Classical.byContradiction
        intro no
        apply tx
        apply (eq _ _).mp
        intro q
        exact Classical.byContradiction (fun notFold =>
          no ⟨q,fun r => (notFold r).elim⟩)
    obtain ⟨q,f⟩ := eventually_all R step each (N+N)
    refine ⟨q,?_⟩
    intro z bz
    have r := f (z+N).toNat (by omega)
    unfold R at r
    rw [show (((z+N).toNat:Int)-(N:Int)) = z by omega] at r
    exact r
  have go : ∀ i j k, j ≤ k → good i j → good i k :=
    fun _ _ _ le ok z bz r => ok z bz (r.mono (a.later le))
  obtain ⟨q,f⟩ := eventually_all good go all N
  exact ⟨q,fun h z bh bz r => f h bh z bz r⟩

theorem local_necessary (a : Asymptotic A)
    (eq : ∀ h z, Persist A h z ↔ T h z) : LocalRule T := by
  refine ⟨fun z => (eq 0 z).symm.trans ((Persist.compatible A).base z),?_⟩
  intro N h z t
  obtain ⟨q,ag⟩ := late_agreement a.1 eq N
  obtain ⟨L,len,mL,sum⟩ := (eq h z).mpr t q
  obtain ⟨i,bq,v,vi,nv⟩ := a.2 q
  have out : ¬ T 1 v := fun e => nv (Persist.one.mp ((eq 1 v).mpr e) (i+1))
  have sub : ∀ x, Packet L v x → A q x := by
    rintro x (rfl | e)
    · exact a.1.later bq _ vi
    · exact mL x e
  refine ⟨L,v,len,sum,out,?_⟩
  intro r s x y bh bz f u
  exact ag _ _ bh bz ((f.mono sub).add ((eq s y).mpr u q))

theorem packet_bounded (L : List Int) (v : Int) : Bounded (Packet L v) := by
  induction L with
  | nil => exact ⟨v.natAbs,fun z e => by simp [Packet] at e; omega⟩
  | cons x L ih =>
    obtain ⟨B,b⟩ := ih
    refine ⟨B+x.natAbs,?_⟩
    intro z e
    rcases e with e | e
    · have := b z (.inl e)
      omega
    · rcases List.mem_cons.mp e with e | e
      · rw [e]
        omega
      · have := b z (.inr e)
        omega

/-- The same fair schedule, now including orders zero and one. -/
def Job (T : Gen) (n h : Nat) (x : Int) : Prop :=
  Request (fun k z => T (k-2) z) n (h+2) x

theorem jobs (q : Nat) (t : T h x) : ∃ n, q ≤ n ∧ Job T n h x :=
  requests (T := fun k z => T (k-2) z) q (by omega : 2 ≤ h+2) t

theorem job_choice (rule : LocalRule T) (n : Nat) :
    ∃ h z, T h z ∧ ∀ k x, Job T n k x → h = k ∧ z = x := by
  by_cases e : ∃ h z, Job T n h z
  · obtain ⟨h,z,r⟩ := e
    refine ⟨h,z,r.2.2.1,?_⟩
    intro k x s
    obtain ⟨p,q⟩ := Request.unique r s
    exact ⟨by omega,q⟩
  · exact ⟨0,0,(rule.base 0).mpr rfl,fun k x j => (e ⟨k,x,j⟩).elim⟩

/-- A packet at time n protects enough residuals to account for any
    earlier terms of a bounded sum. Its entries can be small or large. -/
structure Batch (T : Gen) (n : Nat) where
  P : Family
  prior : Nat
  cap : Nat
  le : prior ≤ cap
  bound : ∀ z, P z → z.natAbs ≤ cap
  outside : ∃ z, P z ∧ ¬ T 1 z
  serves : ∀ h z, Job T n h z → Fold P h z
  safe : Preserves T (prior+n+n*prior) P

theorem build_batch (rule : LocalRule T) (n B : Nat) :
    ∃ p : Batch T n, p.prior = B := by
  obtain ⟨h,z,t,un⟩ := job_choice rule n
  obtain ⟨L,v,len,sum,notMem,test⟩ := rule.sample (B+n+n*B) h z t
  obtain ⟨K,cap⟩ := packet_bounded L v
  refine ⟨⟨Packet L v,B,B+K,by omega,?_,⟨v,.inl rfl,notMem⟩,?_,test⟩,rfl⟩
  · intro x e
    have := cap x e
    omega
  · intro k x j
    obtain ⟨p,q⟩ := un k x j
    exact ⟨L,len.trans p,fun _ e => .inr e,sum.trans q⟩

end


/-! ## Sufficiency of the local condition -/
section

variable {T : Gen} {A : Nat → Family} {C P Q : Family}
  {h n m q k : Nat} {x y : Int}

theorem Fold.partition (r : Fold C h x) (sub : ∀ z, C z → P z ∨ Q z) :
    ∃ i j u v, h = i+j ∧ x = u+v ∧ Fold P i u ∧ Fold Q j v := by
  obtain ⟨L,rfl,p,rfl⟩ := r
  induction L with
  | nil => exact ⟨0,0,0,0,rfl,rfl,Fold.zero _,Fold.zero _⟩
  | cons z L ih =>
    obtain ⟨f,g⟩ := List.forall_mem_cons.mp p
    obtain ⟨i,j,u,v,bl,bs,left,right⟩ := ih g
    rw [List.length_cons,List.sum_cons]
    rcases sub z f with e | e
    · exact ⟨1+i,j,z+u,v,by omega,by omega,(Fold.one.mpr e).add left,right⟩
    · exact ⟨i,1+j,u,z+v,by omega,by omega,left,(Fold.one.mpr e).add right⟩

noncomputable def batches (rule : LocalRule T) : (n : Nat) → Batch T n
  | 0 => (build_batch rule 0 0).choose
  | n+1 => (build_batch rule (n+1) (batches rule n).cap).choose

variable (rule : LocalRule T)

theorem batch_next (n : Nat) :
    (batches rule n).cap = (batches rule (n+1)).prior := by
  simp only [batches]
  exact (build_batch rule (n+1) (batches rule n).cap).choose_spec.symm

theorem batch_before (lt : m < n) :
    (batches rule m).cap ≤ (batches rule n).prior := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [← batch_next]
    by_cases e : m = n
    · subst m
      exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (batches rule n).le

def tailSet (rule : LocalRule T) (q : Nat) (x : Int) : Prop :=
  ∃ j, q ≤ j ∧ (batches rule j).P x

def segment (rule : LocalRule T) (q n : Nat) (x : Int) : Prop :=
  ∃ j, q ≤ j ∧ j < n ∧ (batches rule j).P x

theorem strict_tailSet : Strict (tailSet rule) := by
  intro q
  constructor
  · rintro x ⟨j,le,e⟩
    exact ⟨j,by omega,e⟩
  · obtain ⟨z,p,out⟩ := (batches rule q).outside
    refine ⟨z,⟨q,Nat.le_refl _,p⟩,?_⟩
    rintro ⟨j,lt,r⟩
    have bound := Nat.le_trans ((batches rule q).bound z p) (batch_before rule lt)
    have v := (batches rule j).safe 1 0 z 0 (by omega) (by simp; omega)
      (Fold.one.mpr r) ((rule.base 0).mpr rfl)
    exact out (by simpa using v)

theorem tail_contains (t : T h x) : Persist (tailSet rule) h x := by
  intro q
  obtain ⟨j,bj,f⟩ := jobs q t
  exact ((batches rule j).serves h x f).mono (fun _ e => ⟨j,bj,e⟩)

def Mixed (T : Gen) (P : Family) (h : Nat) (z : Int) : Prop :=
  ∃ i j u v, h = i+j ∧ z = u+v ∧ Fold P i u ∧ T j v

theorem mixed_empty (empty : ∀ z, ¬ P z) (r : Mixed T P h x) : T h x := by
  obtain ⟨i,j,u,v,rfl,rfl,⟨L,rfl,p,rfl⟩,t⟩ := r
  cases L with
  | nil => simpa using t
  | cons z L => exact (empty z (p z (by simp))).elim

theorem list_segment (L : List Int) (p : ∀ z ∈ L, tailSet rule q z) :
    ∃ n, ∀ z ∈ L, segment rule q n z := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons z L ih =>
    obtain ⟨⟨j,bj,e⟩,f⟩ := List.forall_mem_cons.mp p
    obtain ⟨n,b⟩ := ih f
    refine ⟨n+j+1, List.forall_mem_cons.mpr ⟨⟨j,bj,by omega,e⟩,?_⟩⟩
    intro x ex
    obtain ⟨k,bk,lt,r⟩ := b x ex
    exact ⟨k,bk,by omega,r⟩

theorem mixed_segment (r : Fold (tailSet rule q) h x) :
    ∃ n, Mixed T (segment rule q n) h x := by
  obtain ⟨L,rfl,mL,rfl⟩ := r
  obtain ⟨n,sub⟩ := list_segment rule L mL
  exact ⟨n,L.length,0,L.sum,0,rfl,by simp,⟨L,rfl,sub,rfl⟩,(rule.base 0).mpr rfl⟩

/-- Remove the last batch. The earlier partial sum has absolute value
    at most n times the prior bound. Thus the local test reaches precisely
    the residual target needed for this elimination. -/
theorem eliminate_batch (bh : h ≤ n) (bx : x.natAbs ≤ n)
    (r : Mixed T (segment rule q (n+1)) h x) :
    Mixed T (segment rule q n) h x := by
  obtain ⟨i,j,u,v,eh,ex,old,t⟩ := r
  have sub : ∀ z, segment rule q (n+1) z →
      segment rule q n z ∨ (batches rule n).P z := by
    rintro z ⟨l,bl,lt,p⟩
    by_cases e : l = n
    · subst l
      exact .inr p
    · exact .inl ⟨l,bl,by omega,p⟩
  obtain ⟨s,k,z,y,ei,eu,f,g⟩ := old.partition sub
  have earlier : ∀ w, segment rule q n w → w.natAbs ≤ (batches rule n).prior := by
    rintro w ⟨l,_,lt,p⟩
    exact Nat.le_trans ((batches rule l).bound w p) (batch_before rule lt)
  have bz := Nat.le_trans (f.abs_le earlier)
    (Nat.mul_le_mul_right (batches rule n).prior (by omega : s ≤ n))
  have small : (y+v).natAbs ≤ (batches rule n).prior + n + n*(batches rule n).prior := by
    have l := Int.natAbs_sub_le x z
    rw [show y+v = x-z by omega]
    omega
  have result := (batches rule n).safe k j y v (by omega) small g t
  exact ⟨s,k+j,z,y+v,by omega,by omega,f,result⟩

theorem eliminate_all (bh : h ≤ q) (bx : x.natAbs ≤ q)
    (r : Mixed T (segment rule q n) h x) : T h x := by
  induction n with
  | zero =>
    apply mixed_empty _ r
    rintro z ⟨i,_,lt,_⟩
    omega
  | succ n ih =>
    by_cases le : q ≤ n
    · exact ih (eliminate_batch rule (by omega) (by omega) r)
    · apply mixed_empty _ r
      rintro z ⟨i,g,lt,_⟩
      omega

theorem tail_exact : ∀ h z, Persist (tailSet rule) h z ↔ T h z := by
  intro h z
  refine ⟨?_,tail_contains rule⟩
  intro r
  obtain ⟨n,f⟩ := mixed_segment rule (r (h+z.natAbs))
  exact eliminate_all rule (by omega) (by omega) f

/-- A purely local characterization of *all* possible persistent sumsets,
    including infinite ones, of decreasing integer chains. -/
theorem local_realization (T : Gen) :
    (∃ A, Asymptotic A ∧ ∀ h z, Persist A h z ↔ T h z) ↔ LocalRule T := by
  constructor
  · rintro ⟨_,dec,eq⟩
    exact local_necessary dec eq
  · intro rule
    exact ⟨tailSet rule,(strict_tailSet rule).asymptotic,tail_exact rule⟩

def SpectrumPossible (C : Family) (X : Nat → Prop) : Prop :=
  ∃ A, Asymptotic A ∧ HasCore A C ∧ ∀ h, 0 < h → (X h ↔ EqualAt C A h)

/-- Nathanson, arXiv:2604.04781v3, Problem 6 in the fixed semigroup (ℤ,+).
    The right hand side uses only a table T, one finite packet at a time
    and the ordinary h-fold sumsets of the prescribed C. -/
theorem arbitrary_core (C : Family) (X : Nat → Prop) :
    SpectrumPossible C X ↔
      ∃ T, LocalRule T ∧ (∀ z, T 1 z ↔ C z) ∧
        ∀ h, 0 < h → (X h ↔ ∀ z, T h z ↔ Fold C h z) := by
  constructor
  · rintro ⟨A,dec,ca,eq⟩
    exact ⟨Persist A,local_necessary dec (fun _ _ => Iff.rfl),
      fun z => Persist.one.trans (ca z),eq⟩
  · rintro ⟨T,test,core,eq⟩
    refine ⟨tailSet test,(strict_tailSet test).asymptotic,?_,?_⟩
    · intro z
      exact Persist.one.symm.trans ((tail_exact test 1 z).trans (core z))
    · intro h pos
      rw [eq h pos]
      exact ⟨fun t z => (tail_exact test h z).trans (t z),
        fun t z => (tail_exact test h z).symm.trans (t z)⟩

theorem strengthen_decrease (C : Family) (X : Nat → Prop) :
    SpectrumPossible C X ↔ Achieves C X := by
  constructor
  · intro possible
    obtain ⟨T,test,core,eq⟩ := (arbitrary_core C X).mp possible
    refine ⟨tailSet test,strict_tailSet test,?_,?_⟩
    · intro z
      exact Persist.one.symm.trans ((tail_exact test 1 z).trans (core z))
    · intro h pos
      rw [eq h pos]
      exact ⟨fun t z => (tail_exact test h z).trans (t z),
        fun t z => (tail_exact test h z).symm.trans (t z)⟩
  · rintro ⟨A,dec,ca,eq⟩
    exact ⟨A,dec.asymptotic,ca,eq⟩

end


/-! ## A large two-point block -/
section

/-- A fresh two-point block produces y using d copies of M and one of y-dM. -/
def Block (d : Nat) (y M z : Int) : Prop := z = M ∨ z = y - d*M

theorem Block.fold (d : Nat) (y M : Int) : Fold (Block d y M) (d+1) y := by
  refine ⟨(y - d*M) :: List.replicate d M, by simp, ?_, ?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with ha | ha
    · exact Or.inr ha
    · exact Or.inl (List.mem_replicate.mp ha).2
  · have e : (List.replicate d M).sum = d*M := by
      induction d with
      | zero => simp
      | succ n ih =>
        rw [List.replicate_succ, List.sum_cons, ih]
        simp [Int.add_mul, Int.add_comm]
    rw [List.sum_cons, e]
    omega

variable {x y : Int}

/-- At a sufficiently large scale, a bounded sum can use a new block
    only with the prescribed ratio of multiplicities. -/
theorem balance {B N u v d : Nat} {M t : Int}
    (big : B + N*B + N*y.natAbs < M.natAbs)
    (bt : t.natAbs ≤ N*B) (bv : v ≤ N) (bx : x.natAbs ≤ B)
    (eq : x = t + u*M + v*(y - d*M)) :
    u = v*d ∧ x = t + v*y := by
  have e : x - t - v*y = M*((u:Int) - (v:Int)*d) := by
    rw [Int.mul_comm M, Int.sub_mul, Int.mul_assoc]
    rw [Int.mul_sub] at eq
    omega
  have lt : (x - t - v*y).natAbs < M.natAbs := by
    have s₁ := Int.natAbs_sub_le x t
    have s₂ := Int.natAbs_sub_le (x-t) (v*y)
    rw [Int.natAbs_mul, Int.natAbs_natCast] at s₂
    have s₃ := Nat.mul_le_mul_right y.natAbs bv
    omega
  have zero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨_, e⟩ lt
  have nz : M ≠ 0 := by omega
  have ze := (Int.mul_eq_zero.mp (e.symm.trans zero)).resolve_left nz
  constructor
  · apply Int.ofNat_inj.mp
    rw [Int.natCast_mul]
    omega
  · omega

end


/-! ## Exact realization when each row is finite -/
section

variable {T : Gen} {d h k N : Nat} {x y M : Int}

theorem Preserves.mono {P Q : Family} (r : Preserves T N P)
    (sub : ∀ z, Q z → P z) : Preserves T N Q :=
  fun i j z w bh bv f t => r i j z w bh bv (f.mono sub) t

theorem Compatible.fold (a : Compatible T) (f : Fold (T 1) h x) : T h x := by
  obtain ⟨L,rfl,p,rfl⟩ := f
  induction L with
  | nil => exact (a.base 0).mpr rfl
  | cons z L ih =>
    obtain ⟨c,g⟩ := List.forall_mem_cons.mp p
    rw [List.length_cons, List.sum_cons, Nat.add_comm L.length 1]
    exact a.plus 1 L.length z L.sum c (ih g)

theorem Compatible.scale (a : Compatible T) (r : T h x) (v : Nat) : T (v*h) (v*x) := by
  induction v with
  | zero => simpa using (a.base 0).mpr rfl
  | succ n ih => simpa [Nat.succ_mul,Int.add_mul] using a.plus _ _ _ _ ih r

theorem block_counts (r : Fold (Block d y M) k x) :
    ∃ u v, k = u+v ∧ x = u*M + v*(y-d*M) := by
  obtain ⟨L,rfl,p,rfl⟩ := r
  induction L with
  | nil => exact ⟨0,0,rfl,by simp⟩
  | cons w L ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp p
    obtain ⟨u,v,n,e⟩ := ih b
    rw [List.length_cons,List.sum_cons]
    rcases a with rfl | rfl
    · refine ⟨u+1,v,by omega,?_⟩
      rw [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
      omega
    · refine ⟨u,v+1,by omega,?_⟩
      rw [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
      omega

/-- Realize a target of weight d+1 by one fresh block.  A block that is
    longer than the window cannot enter a bounded sum at all. -/
theorem window_block (b : LocalFinite T) (a : Compatible T)
    (N d : Nat) (y : Int) (target : d+1 ≤ N → T (d+1) y) :
    ∃ M, ¬ T 1 M ∧ Preserves T N (fun z => T 1 z ∨ Block d y M z) := by
  obtain ⟨C,cap⟩ := b.prefix (N+1)
  let B := C+N
  let M : Int := ↑(B + N*B + N*y.natAbs + 1)
  have big : B + N*B + N*y.natAbs < M.natAbs := by
    unfold M
    rw [Int.natAbs_natCast]
    omega
  refine ⟨M,?_,?_⟩
  · intro m
    have := cap 1 M (by omega) m
    unfold B at big
    omega
  · intro i j z w bh bz f tw
    obtain ⟨k,l,t,x,ei,ez,ft,fx⟩ :=
      f.partition (P := T 1) (Q := Block d y M) (fun _ e => e)
    obtain ⟨u,v,el,ex⟩ := block_counts fx
    have tt := a.plus _ _ _ _ (a.fold ft) tw
    have bound := cap _ _ (by omega : k+j ≤ N+1) tt
    have eq : z+w = t+w + u*M + v*(y-d*M) := by omega
    by_cases positive : 0 < N
    · have low : N ≤ B := by unfold B; omega
      have hi : C ≤ B := by unfold B; omega
      have bt := Nat.le_trans bound (Nat.le_trans hi (Nat.le_mul_of_pos_left B positive))
      obtain ⟨e₁,e₂⟩ := balance big bt (by omega) (by omega) eq
      have e₃ : i+j = k+j+v*(d+1) := by rw [Nat.mul_succ]; omega
      rw [e₃,e₂]
      by_cases hv : 0 < v
      · have enough := Nat.le_mul_of_pos_left (d+1) hv
        exact a.plus _ _ _ _ tt (a.scale (target (by omega)) v)
      · have zero : v = 0 := by omega
        simpa [zero] using tt
    · have zero : i = 0 := by omega
      rw [zero] at f ⊢
      have hz := Fold.zero_iff.mp f
      simpa [hz] using tw

theorem finite_rule (b : LocalFinite T) (a : Compatible T) : LocalRule T := by
  refine ⟨a.base,?_⟩
  intro N h z t
  by_cases many : 2 ≤ h
  · cases h with
    | zero => omega
    | succ d =>
      obtain ⟨M,out,safe⟩ := window_block b a N d z (fun _ => t)
      obtain ⟨L,len,mL,sum⟩ := Block.fold d z M
      refine ⟨L,M,len,sum,out,safe.mono ?_⟩
      rintro x (e | e)
      · exact .inr (.inl e)
      · exact .inr (mL x e)
  · obtain ⟨M,out,safe⟩ := window_block b a N N 0 (fun small => by omega)
    have r : Fold (T 1) h z := by
      by_cases one : h = 1
      · subst h
        exact Fold.one.mpr t
      · have zero : h = 0 := by omega
        subst h
        exact Fold.zero_iff.mpr ((a.base z).mp t)
    obtain ⟨L,len,mL,sum⟩ := r
    refine ⟨L,M,len,sum,out,safe.mono ?_⟩
    rintro x (e | e)
    · exact .inr (.inl e)
    · exact .inl (mL x e)

theorem realization (b : LocalFinite T) :
    (∃ A, Strict A ∧ ∀ h z, Persist A h z ↔ T h z) ↔ Compatible T := by
  constructor
  · rintro ⟨A, _, e⟩
    have a := Persist.compatible A
    exact ⟨fun z => (e 0 z).symm.trans (a.base z),
      fun i j x y u v => (e _ _).mp (a.plus _ _ _ _ ((e _ _).mpr u) ((e _ _).mpr v))⟩
  · intro a
    have rule := finite_rule b a
    exact ⟨tailSet rule, strict_tailSet rule, tail_exact rule⟩

end


/-! ## Spectra for finite cores -/
section

variable {T G : Gen} {A : Nat → Family} {C : Family} {X : Nat → Prop}
  {q n m h k : Nat} {x y : Int} {u : Nat → Int}

theorem Compatible.close (a : Compatible T) (r : Reach T h x) : T h x := by
  obtain ⟨p, rp⟩ := r
  induction rp with
  | nil => exact (a.base 0).mpr rfl
  | cons _ e _ ih => exact a.plus _ _ _ _ e ih

theorem Reach.zero_iff : Reach G 0 x ↔ x = 0 := by
  constructor
  · rintro ⟨p,r⟩
    have := r.count_le
    exact (r.isNil (by omega)).2
  · rintro rfl
    exact ⟨0, .nil⟩

theorem Reach.one : Reach G 1 x ↔ G 1 x := by
  constructor
  · rintro ⟨p,r⟩
    have := r.count_le
    by_cases e : p = 0
    · have := (r.isNil e).1
      omega
    · exact r.isSingle (by omega)
  · intro g
    exact ⟨1, .single (by decide) g⟩

theorem Reach.compatible (G : Gen) : Compatible (Reach G) := by
  refine ⟨fun _ => Reach.zero_iff, ?_⟩
  rintro i j x y ⟨p,a⟩ ⟨r,b⟩
  exact ⟨_, a.join b⟩

theorem Reach.localFinite (b : LocalFinite G) : LocalFinite (Reach G) := by
  intro h
  obtain ⟨B, cap⟩ := b.prefix (h+1)
  refine ⟨h*B, ?_⟩
  rintro z ⟨p,r⟩
  let f : Gen := fun i x => i ≤ h+1 ∧ G i x
  have rf : Rep f h z p := r.restrict (fun _ _ e a => ⟨by omega, a⟩)
  exact Nat.le_trans (rf.abs_le (fun i x a => cap i x a.1 a.2))
    (Nat.mul_le_mul_right B r.count_le)

/-- Choose a single witness u(k) for each failed order k.  It has
    weight k.  Core elements have weight 1. -/
def Atoms (C : Family) (X : Nat → Prop) (u : Nat → Int) (k : Nat) (z : Int) : Prop :=
  (k = 1 ∧ C z) ∨ (2 ≤ k ∧ ¬ X k ∧ z = u k)

def Certificate (C : Family) (X : Nat → Prop) (u : Nat → Int) : Prop :=
  X 1 ∧
  (∀ h, 2 ≤ h → ¬ X h → ¬ Fold C h (u h)) ∧
  (∀ h, 0 < h → X h → ∀ z, Reach (Atoms C X u) h z → Fold C h z)

theorem Atoms.localFinite (b : Bounded C) (X : Nat → Prop) (u : Nat → Int) :
    LocalFinite (Atoms C X u) := by
  obtain ⟨B, cap⟩ := b
  intro k
  refine ⟨B + (u k).natAbs, ?_⟩
  rintro z (⟨_, e⟩ | ⟨_, _, rfl⟩)
  · have := cap z e
    omega
  · omega

theorem certificate_of_chain (a : HasCore A C)
    (eq : ∀ h, 0 < h → (X h ↔ EqualAt C A h)) :
    ∃ u, Certificate C X u := by
  have choose : ∀ h, ∃ z, 2 ≤ h → ¬ X h → Persist A h z ∧ ¬ Fold C h z := by
    intro h
    by_cases e : 2 ≤ h ∧ ¬ X h
    · obtain ⟨z, g⟩ := a.witness (fun ok => e.2 ((eq h (by omega)).mpr ok))
      exact ⟨z, fun _ _ => g⟩
    · exact ⟨0, fun b no => (e ⟨b,no⟩).elim⟩
  let u := fun h => (choose h).choose
  have props : ∀ h, 2 ≤ h → ¬ X h → Persist A h (u h) ∧ ¬ Fold C h (u h) :=
    fun h => (choose h).choose_spec
  refine ⟨u, (eq 1 (by decide)).mpr a.one, fun h b no => (props h b no).2, ?_⟩
  intro h b xh z r
  apply ((eq h b).mp xh z).mp
  apply (Persist.compatible A).close
  obtain ⟨p,rp⟩ := r
  refine ⟨p,rp.mono ?_⟩
  rintro i w (⟨rfl, ew⟩ | ⟨bi, no, rfl⟩)
  · exact Persist.one.mpr ((a w).mpr ew)
  · exact (props i bi no).1

theorem chain_of_certificate (b : Bounded C) (e : Certificate C X u) :
    Achieves C X := by
  let g := Atoms C X u
  obtain ⟨A, dec, eq⟩ :=
    (realization (Reach.localFinite (Atoms.localFinite b X u))).mpr (Reach.compatible g)
  have a : HasCore A C := by
    intro z
    rw [← Persist.one, eq 1 z, Reach.one]
    simp [Atoms]
  refine ⟨A,dec,a,?_⟩
  intro h pos
  constructor
  · intro xh z
    exact ⟨fun r => e.2.2 h pos xh z ((eq h z).mp r), a.incl⟩
  · intro match'
    apply Classical.byContradiction
    intro miss
    have bh : 2 ≤ h := by
      by_cases one : h = 1
      · subst h
        exact (miss e.1).elim
      · omega
    have atom : g h (u h) := .inr ⟨bh,miss,rfl⟩
    have r : Reach g h (u h) := ⟨1, .single pos atom⟩
    exact e.2.1 h bh miss ((match' _).mp ((eq h _).mpr r))

/-- Necessary and sufficient condition for a spectrum with a given
    finite integer core.  The test mentions no sequence of subsets. -/
theorem finite_core_spectra (b : Bounded C) (X : Nat → Prop) :
    Achieves C X ↔ ∃ u, Certificate C X u := by
  constructor
  · rintro ⟨_,_,a,eq⟩
    exact certificate_of_chain a eq
  · rintro ⟨_,e⟩
    exact chain_of_certificate b e

/-- Empty core: the missing positive orders form an additive semigroup
    (the empty set of missing orders is allowed). -/
theorem empty_core_spectra (X : Nat → Prop) :
    Achieves (fun _ => False) X ↔
      X 1 ∧ ∀ i j, 0 < i → 0 < j → ¬ X i → ¬ X j → ¬ X (i+j) := by
  let E : Family := fun _ => False
  have empty : ∀ i z, 0 < i → ¬ Fold E i z := by
    rintro i z pos ⟨L, e, p, _⟩
    cases L with
    | nil => simp at e; omega
    | cons a L => exact p a (by simp)
  constructor
  · rintro ⟨A, _, a, eq⟩
    refine ⟨(eq 1 (by decide)).mpr a.one, ?_⟩
    intro i j bi bj no₁ no₂ yes
    obtain ⟨x, r, _⟩ := a.witness (fun h => no₁ ((eq i bi).mpr h))
    obtain ⟨y, s, _⟩ := a.witness (fun h => no₂ ((eq j bj).mpr h))
    have := (Persist.compatible A).plus i j x y r s
    exact empty (i+j) (x+y) (by omega) (((eq _ (by omega)).mp yes _).mp this)
  · rintro ⟨one, sum⟩
    let T : Gen := fun i z => z = 0 ∧ (i = 0 ∨ ¬ X i)
    have b : LocalFinite T := fun _ => ⟨0, fun z e => by rw [e.1]; decide⟩
    have c : Compatible T := by
      refine ⟨fun z => by simp [T], ?_⟩
      rintro i j x y ⟨rfl,hi⟩ ⟨rfl,hj⟩
      refine ⟨rfl, ?_⟩
      by_cases ei : i = 0
      · simpa [ei] using hj
      by_cases ej : j = 0
      · simpa [ej] using hi
      exact .inr (sum i j (by omega) (by omega) (hi.resolve_left ei) (hj.resolve_left ej))
    obtain ⟨A, dec, eq⟩ := (realization b).mpr c
    have a : HasCore A E := by
      intro z
      rw [← Persist.one, eq 1 z]
      simp [T, one, E]
    refine ⟨A,dec,a,?_⟩
    intro h pos
    constructor
    · intro yes z
      exact ⟨fun r => (((eq _ _).mp r).2.elim (fun e => by omega)
        (fun no => (no yes).elim)), a.incl⟩
    · intro ok
      exact Classical.byContradiction (fun no =>
        empty h 0 pos ((ok 0).mp ((eq h 0).mpr ⟨rfl,.inr no⟩)))

end


/-! ## Order implications -/
section

variable {A : Nat → Family} {C : Family} {X K : Nat → Prop} {h i n B : Nat} {x y : Int}

/-- No monotonicity assumption is needed on the source family. -/
theorem strict_replacement (b : Bounded C) (a : HasCore A C) :
    ∃ D, Strict D ∧ HasCore D C ∧
      ∀ h, 0 < h → (EqualAt C A h ↔ EqualAt C D h) :=
  (finite_core_spectra b (EqualAt C A)).mpr
    (certificate_of_chain a (fun _ _ => Iff.rfl))

theorem Fold.scale (r : Fold C h x) (n : Nat) : Fold C (n*h) (n*x) := by
  induction n with
  | zero => simpa using Fold.zero C
  | succ n ih => simpa [Nat.succ_mul, Int.add_mul] using ih.add r

/-- Persistent sums generated by one extra value y at order h. -/
def WithOne (C : Family) (h : Nat) (y : Int) (k : Nat) (z : Int) : Prop :=
  ∃ r s x, k = r*h+s ∧ Fold C s x ∧ z = r*y+x

theorem withOne_finite (b : Bounded C) (pos : 0 < h) (y : Int) :
    LocalFinite (WithOne C h y) := by
  obtain ⟨B, cap⟩ := b
  intro k
  refine ⟨k*y.natAbs + k*B, ?_⟩
  rintro z ⟨r,s,x,e,f,rfl⟩
  have hr := Nat.le_mul_of_pos_right r pos
  have u := Int.natAbs_add_le (r*y) x
  rw [Int.natAbs_mul, Int.natAbs_natCast] at u
  have v := Nat.mul_le_mul_right y.natAbs (by omega : r ≤ k)
  have w := Nat.le_trans (f.abs_le cap) (Nat.mul_le_mul_right B (by omega : s ≤ k))
  omega

theorem withOne_base (small : i < h) :
    WithOne C h y i x ↔ Fold C i x := by
  constructor
  · rintro ⟨r,s,z,e,fold,f⟩
    have r0 : r = 0 := by
      by_cases pos : 0 < r
      · have := Nat.le_mul_of_pos_left h pos
        omega
      · omega
    subst r
    simp at e f
    rw [e, f]
    exact fold
  · intro a
    exact ⟨0,i,x,by simp,a,by simp⟩

theorem withOne_compatible (C : Family) (pos : 0 < h) (y : Int) :
    Compatible (WithOne C h y) := by
  refine ⟨fun _ => (withOne_base pos).trans Fold.zero_iff, ?_⟩
  rintro k l z w ⟨r,s,x,e,f,rfl⟩ ⟨t,u,v,a,b,rfl⟩
  refine ⟨r+t,s+u,x+v,?_,f.add b,?_⟩
  · rw [Nat.add_mul]
    omega
  · rw [Int.natCast_add,Int.add_mul]
    omega

theorem one_witness (C : Family) (h : Nat) (y : Int) : WithOne C h y h y :=
  ⟨1,0,0,by simp,Fold.zero C,by simp⟩

theorem one_chain (b : Bounded C) (bh : 2 ≤ h) (y : Int) :
    ∃ A, Strict A ∧ HasCore A C ∧ ∀ i z, Persist A i z ↔ WithOne C h y i z := by
  have pos : 0 < h := by omega
  obtain ⟨A, dec, eq⟩ :=
    (realization (withOne_finite b pos y)).mpr (withOne_compatible C pos y)
  refine ⟨A,dec,?_,eq⟩
  intro z
  exact Persist.one.symm.trans ((eq 1 z).trans
    ((withOne_base (by omega : 1 < h)).trans Fold.one))

/-- Equality at all orders in K forces equality at order h. -/
def Forces (C : Family) (K : Nat → Prop) (h : Nat) : Prop :=
  ∀ A, Strict A → HasCore A C → (∀ k, K k → EqualAt C A k) → EqualAt C A h

/-- Test whether adjoining a single formal atom y of weight h
    changes none of the sumsets of orders in K. -/
def Admissible (C : Family) (K : Nat → Prop) (h : Nat) (y : Int) : Prop :=
  ∀ r s z, K (r*h+s) → Fold C s z → Fold C (r*h+s) (r*y+z)

/-- An exact test for every implication between orders, including
    implications with infinitely many antecedent orders. -/
theorem implication_test (b : Bounded C) (bh : 2 ≤ h) (K : Nat → Prop) :
    Forces C K h ↔ ∀ y, Admissible C K h y → Fold C h y := by
  constructor
  · intro force y ok
    obtain ⟨A,dec,a,e⟩ := one_chain b bh y
    have prem : ∀ k, K k → EqualAt C A k := by
      intro k hk z
      refine ⟨?_,a.incl⟩
      intro r
      obtain ⟨p,s,x,eq,f,rfl⟩ := (e k z).mp r
      subst k
      exact ok p s x hk f
    exact (force A dec a prem y).mp ((e h y).mpr (one_witness C h y))
  · intro test A _ a prem y
    refine ⟨?_,a.incl⟩
    intro r
    apply test y
    intro p s z hk f
    apply (prem _ hk _).mp
    exact fun q => ((r q).scale p).add (a.incl f q)

/-- In the adjacent downward case, the test uses only C and its two
    ordinary sumsets. Here h+1 is the order assumed to satisfy equality. -/
theorem downward_test (b : Bounded C) (bh : 2 ≤ h) :
    Forces C (fun k => k = h+1) h ↔
      ∀ y, (∀ z, C z → Fold C (h+1) (y+z)) → Fold C h y := by
  rw [implication_test b bh]
  constructor
  · intro test y closed
    apply test y
    intro r s z eq f
    change r*h+s = h+1 at eq
    by_cases e : r = 0
    · subst r
      simpa
    by_cases one : r = 1
    · subst r
      rw [Nat.one_mul] at eq
      have es : s = 1 := by omega
      subst s
      simpa using closed z (Fold.one.mp f)
    have two := Nat.mul_le_mul_right h (by omega : 2 ≤ r)
    rw [Nat.two_mul] at two
    omega
  · intro test y ok
    apply test y
    intro z cz
    have r := ok 1 1 z (by simp) (Fold.one.mpr cz)
    simpa using r

/-- The upward implication always fails. One can arrange equality
    simultaneously at *all* lower orders and then fail at h. -/
theorem first_failure (b : Bounded C) (bh : 2 ≤ h) :
    ∃ A, Strict A ∧ HasCore A C ∧ (∀ k, k < h → EqualAt C A k) ∧ ¬ EqualAt C A h := by
  obtain ⟨B, cap⟩ := b
  let y : Int := ↑(h*B+1)
  obtain ⟨A,dec,a,e⟩ := one_chain ⟨B,cap⟩ bh y
  refine ⟨A,dec,a,fun k lt z => (e k z).trans (withOne_base lt),?_⟩
  intro ok
  have : Fold C h y := (ok y).mp ((e h y).mpr (one_witness C h y))
  have r := this.abs_le cap
  unfold y at r
  rw [Int.natAbs_natCast] at r
  omega

end


/-! ## Shortening a representation -/
section

/-
  A large-order bound.  The proof uses just a pigeonhole argument on
  the residues of partial sums.  It does not assume any structural theorem
  about iterated sumsets.
-/

def residues (d : Nat) (s : Int) : List Int → List Nat
  | [] => [(s % (d:Int)).toNat]
  | z :: L => (s % (d:Int)).toNat :: residues d (s+z) L

theorem residues_length (d : Nat) (s : Int) (L : List Int) :
    (residues d s L).length = L.length+1 := by
  induction L generalizing s with
  | nil => rfl
  | cons z L ih => simp [residues, ih]

theorem residues_mem {d : Nat} {s : Int} {L : List Int} {u : Nat}
    (m : u ∈ residues d s L) :
    ∃ P Q, L = P ++ Q ∧ ((s+P.sum) % (d:Int)).toNat = u := by
  induction L generalizing s with
  | nil =>
    simp [residues] at m
    exact ⟨[],[],rfl,by simpa using m.symm⟩
  | cons z L ih =>
    rw [residues] at m
    rcases List.mem_cons.mp m with e | m
    · exact ⟨[],z::L,rfl,by simpa using e.symm⟩
    · obtain ⟨P,Q,rfl,e⟩ := ih m
      exact ⟨z::P,Q,rfl,by simpa only [List.sum_cons,Int.add_assoc] using e⟩

theorem duplicate_residue {d : Nat} (pos : 0 < d) (s : Int) (L : List Int)
    (r : ¬(residues d s L).Nodup) :
    ∃ P Y Q, L = P ++ (Y ++ Q) ∧ 0 < Y.length ∧ Y.sum % (d:Int) = 0 := by
  induction L generalizing s with
  | nil => simp [residues] at r
  | cons z L ih =>
    rw [residues, List.nodup_cons] at r
    by_cases e : (s % (d:Int)).toNat ∈ residues d (s+z) L
    · obtain ⟨P,Q,rfl,eq⟩ := residues_mem e
      have nz : (d:Int) ≠ 0 := by omega
      have lo₁ := Int.emod_nonneg (s+z+P.sum) nz
      have lo₂ := Int.emod_nonneg s nz
      have w : (s+z+P.sum) % (d:Int) = s % (d:Int) := by omega
      have v := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp w
      rw [show s+z+P.sum-s = z+P.sum by omega] at v
      exact ⟨[],z::P,Q,rfl,by simp,v⟩
    · obtain ⟨P,Y,Q,rfl,b,v⟩ := ih (s+z) (fun nodup => r ⟨e,nodup⟩)
      exact ⟨z::P,Y,Q,rfl,b,v⟩

/-- A list of at least d integers contains a nonempty consecutive
    sublist whose sum is a multiple of d. -/
theorem divisible_block {d : Nat} (pos : 0 < d) (L : List Int) (big : d ≤ L.length) :
    ∃ P Y Q, L = P ++ (Y ++ Q) ∧ 0 < Y.length ∧ Y.sum % (d:Int) = 0 := by
  apply duplicate_residue pos 0 L
  intro nodup
  have sub : residues d 0 L ⊆ List.range d := by
    intro u m
    obtain ⟨P,Q,_,rfl⟩ := residues_mem m
    have := Int.emod_lt_of_pos (0+P.sum) (by omega : 0 < (d:Int))
    exact List.mem_range.mpr (by omega)
  have le := nodup.length_le_of_subset sub
  rw [residues_length,List.length_range] at le
  omega

variable {C : Family} {h d : Nat} {x y : Int}

theorem sum_nonneg (lo : ∀ z, C z → 0 ≤ z) (L : List Int)
    (p : ∀ z ∈ L, C z) : 0 ≤ L.sum := by
  induction L with
  | nil => simp
  | cons z L ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp p
    exact Int.add_nonneg (lo z a) (ih b)

/-- Each removable block of sum q*d can be represented by q copies of d.
    The final remainder uses at most d-1 terms. -/
theorem short_list (pos : 0 < d) (lo : ∀ z, C z → 0 ≤ z) (top : C (d:Int))
    (L : List Int) (p : ∀ z ∈ L, C z) :
    ∃ n, Fold C n L.sum ∧ (n:Int)*d ≤ L.sum + (↑(d-1:Nat) : Int)*d := by
  by_cases small : L.length < d
  · have a := sum_nonneg lo L p
    have b := Int.mul_le_mul_of_nonneg_right
      (by omega : (L.length:Int) ≤ ↑(d-1:Nat)) (by omega : 0 ≤ (d:Int))
    exact ⟨L.length, ⟨L,rfl,p,rfl⟩, by omega⟩
  · obtain ⟨P,Y,Q,split,lt,div⟩ := divisible_block pos L (by omega)
    rw [split] at p ⊢
    have yp : ∀ z ∈ Y, C z := fun z e =>
      p z (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl e))))
    have rest : ∀ z ∈ P ++ Q, C z := by
      intro z e
      rcases List.mem_append.mp e with e | e
      · exact p z (List.mem_append.mpr (.inl e))
      · exact p z (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr e))))
    obtain ⟨n,fn,bn⟩ := short_list pos lo top (P++Q) rest
    let q := (Y.sum / (d:Int)).toNat
    have bq := Int.ediv_nonneg (sum_nonneg lo Y yp) (by omega : 0 ≤ (d:Int))
    have eq : (q:Int)*d = Y.sum := by
      have e := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero div)
      rw [Int.mul_comm]
      unfold q
      rw [Int.toNat_of_nonneg bq]
      exact e
    have fy : Fold C q Y.sum := by
      have a := (Fold.one.mpr top).scale q
      rw [Nat.mul_one,eq] at a
      exact a
    have e : (P ++ (Y ++ Q)).sum = (P ++ Q).sum + Y.sum := by
      simp only [List.sum_append]
      omega
    refine ⟨n+q,?_,?_⟩
    · rw [e]
      exact fn.add fy
    · rw [e, Int.natCast_add, Int.add_mul, eq]
      omega
termination_by L.length
decreasing_by rw [split]; simp only [List.length_append]; omega

theorem fits (pos : 0 < d) (lo : ∀ z, C z → 0 ≤ z) (top : C (d:Int)) (zero : C 0)
    (large : 2*(d-1) ≤ h) (half : 2*y ≤ (h:Int)*d) {k : Nat} (r : Fold C k y) :
    Fold C h y := by
  obtain ⟨L,_,p,rfl⟩ := r
  obtain ⟨n,fn,bn⟩ := short_list pos lo top L p
  have mul := Int.mul_le_mul_of_nonneg_right
    (by omega : 2*(↑(d-1:Nat) : Int) ≤ (h:Int)) (by omega : 0 ≤ (d:Int))
  rw [Int.mul_assoc] at mul
  have cmp := Int.le_of_mul_le_mul_right (by omega : (n:Int)*d ≤ (h:Int)*d)
    (by omega : 0 < (d:Int))
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (by omega : n ≤ h)
  rw [e]
  simpa using fn.add ((Fold.one.mpr zero).scale j)

/-- Affine images of lists and their sums. -/
theorem Fold.image {D : Family} (r : Fold C h x) (s t : Int)
    (point : ∀ z, C z → D (s*z+t)) : Fold D h (s*x+h*t) := by
  obtain ⟨L,rfl,p,rfl⟩ := r
  induction L with
  | nil => simpa using Fold.zero D
  | cons z L ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp p
    have f := (Fold.one.mpr (point z a)).add (ih b)
    rw [List.length_cons,List.sum_cons,Int.natCast_add,Int.natCast_one,
        Int.add_mul,Int.one_mul,Int.mul_add]
    rw [Nat.add_comm 1] at f
    rw [show s*z+s*L.sum+(L.length*t+t) = (s*z+t)+(s*L.sum+L.length*t) by omega]
    exact f

end


/-! ## Behavior at large orders -/
section

/-- The prescribed core is nonempty and has minimum a and maximum b. -/
structure Ends (C : Family) (a b : Int) : Prop where
  left : C a
  right : C b
  mid : ∀ z, C z → a ≤ z ∧ z ≤ b

variable {C : Family} {A : Nat → Family} {a b x y : Int} {h k d : Nat}
  {X : Nat → Prop}

theorem least_nat {P : Nat → Prop} (nonempty : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n,p⟩ := nonempty
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ m, m < n ∧ P m
    · obtain ⟨m,lt,r⟩ := earlier
      exact ih m lt r
    · refine ⟨n,p,?_⟩
      intro m r
      by_cases lt : m < n
      · exact (earlier ⟨m,lt,r⟩).elim
      · omega

theorem first_int (cap : Bounded C) (nonempty : ∃ x, C x) :
    ∃ a, C a ∧ ∀ z, C z → a ≤ z := by
  obtain ⟨N, bound⟩ := cap
  obtain ⟨x,hx⟩ := nonempty
  let P := fun n : Nat => ∃ z, C z ∧ z+(N:Int) = n
  have p : P (x+N).toNat := by
    have := bound x hx
    exact ⟨x,hx,by omega⟩
  obtain ⟨k,⟨a,ha,hk⟩,min⟩ := least_nat (P := P) ⟨_,p⟩
  refine ⟨a,ha,?_⟩
  intro z hz
  have := bound z hz
  have l := min (z+N).toNat ⟨z,hz,by omega⟩
  omega

theorem endpoints (cap : Bounded C) (nonempty : ∃ x, C x) :
    ∃ a b, Ends C a b := by
  obtain ⟨a,ha,lo⟩ := first_int cap nonempty
  obtain ⟨N,bound⟩ := cap
  let P := fun z => C (-z)
  have bp : Bounded P := ⟨N,fun z e => by simpa using bound (-z) e⟩
  obtain ⟨v,hv,hi⟩ := first_int bp ⟨-a,by simp [P,ha]⟩
  refine ⟨a,-v,ha,hv,?_⟩
  intro z e
  have := hi (-z) (by simp [P,e])
  exact ⟨lo z e, by omega⟩

theorem Ends.bounded (e : Ends C a b) : Bounded C := by
  refine ⟨a.natAbs+b.natAbs,?_⟩
  intro z hz
  have := e.mid z hz
  omega

theorem Fold.range (r : Fold C h y) (e : Ends C a b) :
    h*a ≤ y ∧ y ≤ h*b := by
  obtain ⟨L,rfl,p,rfl⟩ := r
  induction L with
  | nil => simp
  | cons z L ih =>
    obtain ⟨f,g⟩ := List.forall_mem_cons.mp p
    have m := e.mid z f
    have n := ih g
    simp only [List.sum_cons, List.length_cons, Int.natCast_add, Int.natCast_one,
      Int.add_mul, Int.one_mul]
    omega

theorem Fold.repeat (h : Nat) (u : C x) : Fold C h (h*x) := by
  simpa using (Fold.one.mpr u).scale h

/-- A convenient explicit bound, with no optimality claim. -/
def threshold (a b : Int) : Nat := 2*((b-a).toNat - 1)

/-- Beyond the threshold, testing the two ends of a translate of kC
    suffices to test membership in hC. -/
theorem endpoint_test (e : Ends C a b) (large : threshold a b ≤ h)
    (left : Fold C (h+k) (y+k*a)) (right : Fold C (h+k) (y+k*b)) :
    Fold C h y := by
  let d := (b-a).toNat
  have ord := (e.mid a e.left).2
  have ed : (d:Int) = b-a := by unfold d; omega
  by_cases pos : 0 < d
  · by_cases low : 2*(y-h*a) ≤ (h:Int)*d
    · let P : Family := fun z => C (z+a)
      have lo : ∀ z, P z → 0 ≤ z := by
        intro z ez
        have := (e.mid (z+a) ez).1
        omega
      have top : P d := by unfold P; rw [ed, show b-a+a = b by omega]; exact e.right
      have zero : P 0 := by simpa [P] using e.left
      have r : Fold P (h+k) (y-h*a) := by
        have v := left.image (D := P) 1 (-a) (fun z f => by
          unfold P
          rw [Int.one_mul,show z + -a + a = z by omega]
          exact f)
        rw [Int.one_mul,Int.natCast_add,Int.mul_neg,Int.add_mul] at v
        rw [show y+k*a + -(h*a+k*a) = y-h*a by omega] at v
        exact v
      have shrunk := fits pos lo top zero large low r
      have out := shrunk.image (D := C) 1 a (fun z f => by simpa only [Int.one_mul] using f)
      rw [Int.one_mul,show y-h*a+h*a = y by omega] at out
      exact out
    · let P : Family := fun z => C (b-z)
      have lo : ∀ z, P z → 0 ≤ z := by
        intro z ez
        have := (e.mid (b-z) ez).2
        omega
      have top : P d := by unfold P; rw [ed,show b-(b-a) = a by omega]; exact e.left
      have zero : P 0 := by simpa [P] using e.right
      have r : Fold P (h+k) (h*b-y) := by
        have v := right.image (D := P) (-1) b (fun z f => by
          unfold P
          rw [Int.neg_mul,Int.one_mul,show b-(-z + b) = z by omega]
          exact f)
        rw [Int.neg_mul,Int.one_mul,Int.natCast_add,Int.add_mul] at v
        rw [show -(y+k*b) + (h*b+k*b) = h*b-y by omega] at v
        exact v
      have high : 2*(h*b-y) ≤ (h:Int)*d := by
        rw [ed,Int.mul_sub (h:Int) b a] at low ⊢
        omega
      have shrunk := fits pos lo top zero large high r
      have out := shrunk.image (D := C) (-1) b (fun z f => by
        rw [Int.neg_mul,Int.one_mul,show -z+b = b-z by omega]
        exact f)
      rw [Int.neg_mul,Int.one_mul,show -(h*b-y)+h*b = y by omega] at out
      exact out
  · have same : a = b := by omega
    subst b
    have bound := left.range e
    rw [Int.natCast_add,Int.add_mul] at bound
    rw [show y = h*a by omega]
    exact Fold.repeat h e.left

theorem add_core (ca : HasCore A C) (r : Persist A h y) (z : C x) (k : Nat) :
    Persist A (h+k) (y+k*x) :=
  (Persist.compatible A).plus _ _ _ _ r (ca.incl (Fold.repeat k z))

/-- Above the explicit bound, once an order fails, every larger order fails. -/
theorem tail_monotone (e : Ends C a b) (ca : HasCore A C)
    (large : threshold a b ≤ h) (le : h ≤ k) (ok : EqualAt C A k) :
    EqualAt C A h := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  intro y
  refine ⟨?_,ca.incl⟩
  intro r
  exact endpoint_test e large ((ok _).mp (add_core ca r e.left j))
    ((ok _).mp (add_core ca r e.right j))

theorem finite_or_cofinite (b : Bounded C) (ne : ∃ z, C z) (r : Achieves C X) :
    (∃ n, ∀ k, n ≤ k → ¬ X k) ∨ (∃ n, ∀ k, n ≤ k → X k) := by
  obtain ⟨a,u,e⟩ := endpoints b ne
  obtain ⟨A,_,ca,eq⟩ := r
  let n := threshold a u + 1
  by_cases gap : ∃ h, n ≤ h ∧ ¬ X h
  · obtain ⟨h,bh,no⟩ := gap
    unfold n at bh
    left
    refine ⟨h,?_⟩
    intro k bk xk
    exact no ((eq h (by omega)).mpr
      (tail_monotone e ca (by omega) bk ((eq k (by omega)).mp xk)))
  · exact .inr ⟨n, fun k bk => Classical.byContradiction (fun no => gap ⟨k,bk,no⟩)⟩

end


/-! ## Finite criterion -/
section

/-! Finite description for nonempty prescribed cores. -/

def PrefixTail (X : Nat → Prop) (L : Nat) : Prop :=
  ∀ i k, L ≤ i → i ≤ k → X k → X i

/-- An omitted order below L that precedes a required order at most L. -/
def Need (X : Nat → Prop) (L i : Nat) : Prop :=
  2 ≤ i ∧ i < L ∧ ¬ X i ∧ ∃ k, i ≤ k ∧ k ≤ L ∧ X k

def SmallAtoms (C : Family) (X : Nat → Prop) (L : Nat) (u : Nat → Int) (i : Nat)
    (z : Int) : Prop := (i = 1 ∧ C z) ∨ (Need X L i ∧ z = u i)

/-- Each relevant omitted order gets a single integer from a finite
    interval. Only orders through L need to be checked. -/
structure Tests (C : Family) (a b : Int) (X : Nat → Prop) (L : Nat)
    (u : Nat → Int) : Prop where
  one : X 1
  witnesses : ∀ i, Need X L i → i*a ≤ u i ∧ u i ≤ i*b ∧ ¬ Fold C i (u i)
  unused : ∀ i, ¬ Need X L i → u i = 0
  check : ∀ i, 0 < i → i ≤ L → X i → ∀ z, Reach (SmallAtoms C X L u) i z → Fold C i z

variable {C : Family} {G : Gen} {a b x y : Int} {i j k h L p : Nat}
  {X : Nat → Prop} {u v : Nat → Int}

theorem Reach.pad (r : Reach G i y) (tag : ∀ z, C z → G 1 z) (w : C x) (j : Nat) :
    Reach G (i+j) (y+j*x) := by
  obtain ⟨p,rp⟩ := r
  exact ⟨_, rp.join ((Fold.repeat j w).rep tag)⟩

theorem realized_tail (e : Ends C a b) (l : 2 ≤ L) (t : threshold a b ≤ L)
    (r : Achieves C X) : PrefixTail X L := by
  obtain ⟨A,_,ca,eq⟩ := r
  intro i k hi le xk
  exact (eq i (by omega)).mpr
    (tail_monotone e ca (by omega) le ((eq k (by omega)).mp xk))

theorem within_bounds (e : Ends C a b) (cert : Certificate C X v)
    (need : Need X L i) : i*a ≤ v i ∧ v i ≤ i*b := by
  obtain ⟨lower,_,bad,k,le,_,yes⟩ := need
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  have r : Reach (Atoms C X v) i (v i) :=
    ⟨1,.single (by omega) (.inr ⟨lower,bad,rfl⟩)⟩
  have tag : ∀ z, C z → Atoms C X v 1 z := fun _ hz => .inl ⟨rfl,hz⟩
  have l := (cert.2.2 _ (by omega) yes _ (r.pad tag e.left j)).range e
  have u := (cert.2.2 _ (by omega) yes _ (r.pad tag e.right j)).range e
  simp only [Int.natCast_add, Int.add_mul] at l u
  omega

theorem tests_of_certificate (e : Ends C a b) (cert : Certificate C X v) (L : Nat) :
    ∃ u, Tests C a b X L u := by
  classical
  let u := fun i => if Need X L i then v i else 0
  refine ⟨u,cert.1,?_,?_,?_⟩
  · intro i nd
    rw [show u i = v i by simp [u,nd]]
    have d := within_bounds e cert nd
    exact ⟨d.1,d.2,cert.2.1 i nd.1 nd.2.2.1⟩
  · intro i no
    simp [u,no]
  · rintro i pos _ yes z ⟨p,r⟩
    apply cert.2.2 i pos yes z
    refine ⟨p,r.mono ?_⟩
    rintro k w (atom | ⟨nd,rfl⟩)
    · exact .inl atom
    · exact .inr ⟨nd.1,nd.2.2.1,by simp [u,nd]⟩

/-- Membership after padding by a suitable number of either endpoint. -/
def Padded (C : Family) (a b : Int) (h : Nat) (y : Int) : Prop :=
  ∃ j, Fold C (h+j) (y+j*a) ∧ Fold C (h+j) (y+j*b)

theorem Padded.add (r : Padded C a b h x) (s : Padded C a b k y) :
    Padded C a b (h+k) (x+y) := by
  obtain ⟨i,la,lb⟩ := r
  obtain ⟨j,ra,rb⟩ := s
  refine ⟨i+j, ?_, ?_⟩
  · rw [show h+k+(i+j) = h+i+(k+j) by omega, Int.natCast_add, Int.add_mul,
      show x+y+(i*a+j*a) = x+i*a+(y+j*a) by omega]
    exact la.add ra
  · rw [show h+k+(i+j) = h+i+(k+j) by omega, Int.natCast_add, Int.add_mul,
      show x+y+(i*b+j*b) = x+i*b+(y+j*b) by omega]
    exact lb.add rb

theorem Rep.padded (r : Rep G h x p)
    (tag : ∀ i z, G i z → Padded C a b i z) : Padded C a b h x := by
  induction r with
  | nil => exact ⟨0,by simpa using Fold.zero C,by simpa using Fold.zero C⟩
  | cons _ a _ ih => exact (tag _ _ a).add ih

theorem Tests.large (uok : Tests C a b X L u) (e : Ends C a b)
    (l : 2 ≤ L) (t : threshold a b ≤ L) (xl : X L) (big : L ≤ h)
    (r : Reach (SmallAtoms C X L u) h x) : Fold C h x := by
  have tag : ∀ z, C z → SmallAtoms C X L u 1 z := fun _ hz => .inl ⟨rfl,hz⟩
  have pad : ∀ i z, SmallAtoms C X L u i z → Padded C a b i z := by
    intro i z atom
    have bounds : 0 < i ∧ i ≤ L := by
      rcases atom with ⟨rfl,_⟩ | ⟨nd,_⟩
      · omega
      · exact ⟨Nat.lt_of_lt_of_le (by decide) nd.1,Nat.le_of_lt nd.2.1⟩
    have base : Reach (SmallAtoms C X L u) i z := ⟨1,.single bounds.1 atom⟩
    obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le bounds.2
    have k := uok.check (i+j) (by omega) (by omega) (by rw [←eq]; exact xl)
    exact ⟨j, k _ (base.pad tag e.left j), k _ (base.pad tag e.right j)⟩
  obtain ⟨p,rp⟩ := r
  obtain ⟨j,a',b'⟩ := rp.padded pad
  exact endpoint_test e (Nat.le_trans t big) a' b'

theorem certificate_of_tests (e : Ends C a b)
    (l : 2 ≤ L) (t : threshold a b ≤ L) (tail : PrefixTail X L)
    (uok : Tests C a b X L u) : ∃ v, Certificate C X v := by
  classical
  let v := fun i : Nat => if Need X L i then u i else i*a-1
  refine ⟨v,uok.one,?_,?_⟩
  · intro i _ _ impossible
    by_cases nd : Need X L i
    · rw [show v i = u i by simp [v,nd]] at impossible
      exact (uok.witnesses i nd).2.2 impossible
    · have bad := (impossible.range e).1
      rw [show v i = i*a-1 by simp [v,nd]] at bad
      omega
  · rintro h pos yes z ⟨p,rp⟩
    have pp : p ≠ 0 := fun eq => (Nat.ne_of_gt pos) (rp.isNil eq).1
    have rs : Reach (SmallAtoms C X L u) h z := by
      refine ⟨p,rp.restrict ?_⟩
      rintro i y le (atom | ⟨bi,no,rfl⟩)
      · exact .inl atom
      · have ih : i ≤ h := by omega
        have il : i < L := by
          by_cases ge : L ≤ i
          · exact (no (tail i h ge ih yes)).elim
          · omega
        have nd : Need X L i := by
          refine ⟨bi,il,no,?_⟩
          by_cases small : h ≤ L
          · exact ⟨h,ih,small,yes⟩
          · exact ⟨L,by omega,Nat.le_refl _,tail L h (Nat.le_refl _) (by omega) yes⟩
        exact .inr ⟨nd,by simp [v,nd]⟩
    by_cases small : h ≤ L
    · exact uok.check h pos small yes z rs
    · exact uok.large e l t (tail L h (Nat.le_refl _) (by omega) yes) (by omega) rs

/-- Finite classification for prescribed nonempty finite integer cores.
    After order L the valid orders form an initial segment of that tail.
    Apart from this shape requirement, only the first L orders enter
    the finite witness test. One may use L = max 2 (threshold a b). -/
theorem finite_recipe (e : Ends C a b) (l : 2 ≤ L) (t : threshold a b ≤ L)
    (X : Nat → Prop) :
    Achieves C X ↔ PrefixTail X L ∧ ∃ u, Tests C a b X L u := by
  constructor
  · intro r
    obtain ⟨v,cert⟩ := (finite_core_spectra e.bounded X).mp r
    exact ⟨realized_tail e l t r,tests_of_certificate e cert L⟩
  · rintro ⟨tail,u,ok⟩
    exact (finite_core_spectra e.bounded X).mpr (certificate_of_tests e l t tail ok)

end


/-! ## Single-order witnesses in a finite digit set -/
section

/-! Finite sets of digits. The single-order idea is adapted from
    Elias Badalov, *Sumset intersection spectra with a common core in every
    infinite abelian group*, DOI 10.6084/m9.figshare.35188537, §3.
    Here only finitely many coordinates are needed at a time. -/

def Ordinary (C : Family) : Gen := fun h z => Fold C h z

structure Supports (X : Nat → Prop) (C : Family) (T : Gen) : Prop where
  finite : LocalFinite T
  closed : Compatible T
  core : ∀ z, T 1 z ↔ C z
  spec : ∀ h, 0 < h → (X h ↔ ∀ z, T h z ↔ Fold C h z)

variable {X Y : Nat → Prop} {C D : Family} {T W : Gen} {h d i : Nat} {x z y : Int}

theorem Supports.achieves (s : Supports X C T) : Achieves C X := by
  obtain ⟨A,dec,eq⟩ := (realization s.finite).mpr s.closed
  refine ⟨A,dec,fun z => Persist.one.symm.trans ((eq 1 z).trans (s.core z)),?_⟩
  intro h pos
  rw [s.spec h pos]
  exact ⟨fun t z => (eq h z).trans (t z),fun t z => (eq h z).symm.trans (t z)⟩

theorem Supports.incl (s : Supports X C T) (f : Fold C h z) : T h z :=
  s.closed.fold (f.mono (fun u e => (s.core u).mpr e))

theorem ordinary_finite (b : Bounded C) : LocalFinite (Ordinary C) := by
  obtain ⟨B, cap⟩ := b
  exact fun h => ⟨h*B,fun _ e => Fold.abs_le e cap⟩

theorem ordinary_closed (C : Family) : Compatible (Ordinary C) :=
  ⟨fun _ => Fold.zero_iff,fun _ _ _ _ a b => Fold.add a b⟩

theorem Fold.succ_iff :
    Fold C (h+1) x ↔ ∃ y z, C y ∧ Fold C h z ∧ x = y+z := by
  constructor
  · rintro ⟨L,len,p,rfl⟩
    cases L with
    | nil => simp at len
    | cons y L =>
      obtain ⟨a,b⟩ := List.forall_mem_cons.mp p
      exact ⟨y,L.sum,a,⟨L,by simpa using len,b,rfl⟩,List.sum_cons⟩
  · rintro ⟨y,z,a,b,rfl⟩
    rw [Nat.add_comm h 1]
    exact (Fold.one.mpr a).add b

def Digit (d : Nat) (x : Int) : Prop :=
  x = 0 ∨ x = 1 ∨ x = (d:Int)+2 ∨ x = (d:Int)+3

theorem digit_ends (d : Nat) : Ends (Digit d) 0 (d+3) := by
  refine ⟨.inl rfl,.inr (.inr (.inr rfl)),?_⟩
  intro z e
  unfold Digit at e
  omega

theorem digit_ones (d : Nat) : Fold (Digit d) d (d:Int) := by
  have one : Digit d 1 := .inr (.inl rfl)
  simpa using Fold.repeat d one

theorem digit_gap (d : Nat) : ¬ Fold (Digit d) d (d+1) := by
  have bound : ∀ n z, Fold (Digit d) n z → z ≤ (n:Int) ∨ (d:Int)+2 ≤ z := by
    intro n
    induction n with
    | zero =>
      intro z r
      have := Fold.zero_iff.mp r
      omega
    | succ n ih =>
      intro z r
      obtain ⟨u,v,du,fv,rfl⟩ := Fold.succ_iff.mp r
      have a := ih v fv
      have p := (digit_ends d).mid u du
      have q := (fv.range (digit_ends d)).1
      rw [Int.mul_zero] at q
      unfold Digit at du
      omega
  intro r
  have := bound d _ r
  omega

theorem zero_pad (zero : C 0) (f : Fold C h z) (le : h ≤ i) : Fold C i z := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  simpa using f.add (Fold.repeat j zero)

theorem absorb_digit (big : 2 ≤ d) (e : Digit d z) :
    Fold (Digit d) (d+1) (d+1+z) := by
  have zero : Digit d 0 := .inl rfl
  have one : Digit d 1 := .inr (.inl rfl)
  have lo : Digit d (d+2) := .inr (.inr (.inl rfl))
  have hi : Digit d (d+3) := .inr (.inr (.inr rfl))
  rcases e with rfl | rfl | rfl | rfl
  · simpa using (digit_ones d).add (Fold.one.mpr one)
  · rw [show (d:Int)+1+1 = d+2 by omega]
    exact zero_pad zero (Fold.one.mpr lo) (by omega)
  · rw [show (d:Int)+1+(d+2) = d+(d+3) by omega]
    exact (digit_ones d).add (Fold.one.mpr hi)
  · rw [show (d:Int)+1+(d+3) = (d+2)+(d+2) by omega]
    exact zero_pad zero ((Fold.one.mpr lo).add (Fold.one.mpr lo)) (by omega)

theorem absorb_pair (big : 2 ≤ d) :
    Fold (Digit d) (d+d) ((d:Int)+1+(d+1)) := by
  have lo : Digit d (d+2) := .inr (.inr (.inl rfl))
  rw [show (d:Int)+1+(d+1) = d+(d+2) by omega]
  exact zero_pad (.inl rfl) ((digit_ones d).add (Fold.one.mpr lo)) (by omega)

theorem absorb_with_rest (big : 2 ≤ d) (pos : 0 < h)
    (r : Fold (Digit d) h z) : Fold (Digit d) (d+h) (d+1+z) := by
  cases h with
  | zero => omega
  | succ h =>
    obtain ⟨u,v,e,f,rfl⟩ := Fold.succ_iff.mp r
    rw [show d+(h+1) = (d+1)+h by omega, ← Int.add_assoc]
    exact (absorb_digit big e).add f

theorem all_but_one (big : 2 ≤ d) (ne : h ≠ d) :
    WithOne (Digit d) d (d+1) h z ↔ Fold (Digit d) h z := by
  constructor
  · rintro ⟨r,s,x,rfl,f,rfl⟩
    by_cases pos : 0 < s
    · clear ne
      induction r with
      | zero => simpa
      | succ r ih =>
        rw [Nat.succ_mul,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
        rw [show r*d+d+s = d+(r*d+s) by omega,
          show (r:Int)*(d+1)+(d+1)+x = d+1+(r*(d+1)+x) by omega]
        exact absorb_with_rest big (by omega) ih
    · have e : s = 0 := by omega
      subst s
      have x0 := Fold.zero_iff.mp f
      subst x
      simp only [Nat.add_zero,Int.add_zero] at ne ⊢
      cases r with
      | zero => simpa using Fold.zero (Digit d)
      | succ r =>
        cases r with
        | zero => simp at ne
        | succ r =>
          clear ne f
          induction r with
          | zero =>
            simpa only [Nat.succ_mul,Nat.zero_mul,Nat.zero_add,Int.natCast_add,
              Int.natCast_one,Int.natCast_zero,Int.add_mul,Int.one_mul,
              Int.zero_mul,Int.zero_add] using absorb_pair big
          | succ r ih =>
            rw [Nat.succ_mul,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
            rw [Nat.add_comm,Int.add_comm]
            exact absorb_with_rest big (Nat.mul_pos (by omega) (by omega)) ih
  · intro r
    exact ⟨0,h,z,by simp,r,by simp⟩

theorem digit_support (big : 2 ≤ d) (P : Prop) :
    ∃ W, Supports (fun h => h ≠ d ∨ P) (Digit d) W ∧
      ∀ i z, W i z → WithOne (Digit d) d (d+1) i z := by
  have b := (digit_ends d).bounded
  by_cases p : P
  · refine ⟨Ordinary (Digit d),⟨ordinary_finite b,ordinary_closed _,fun _ => Fold.one,?_⟩,
      fun i z r => ⟨0,i,z,by simp,r,by simp⟩⟩
    intro i _
    exact ⟨fun _ _ => Iff.rfl,fun _ => .inr p⟩
  · have pos : 0 < d := by omega
    refine ⟨WithOne (Digit d) d (d+1),
      ⟨withOne_finite b pos _,withOne_compatible _ pos _,
        fun _ => (withOne_base (by omega : 1 < d)).trans Fold.one,?_⟩,fun _ _ => id⟩
    intro h _
    constructor
    · intro ok z
      exact all_but_one big (ok.resolve_right p)
    · intro ok
      left
      intro eq
      subst h
      exact digit_gap d ((ok _).mp (one_witness _ _ _))

end


/-! ## Finite products of digit sets -/
section

/-- Pack a pair by scaling the first coordinate. No positivity assumption
    on the coordinates themselves is needed. -/
def Pack (M : Int) (C D : Family) (z : Int) : Prop :=
  ∃ x y, C x ∧ D y ∧ z = x*M+y

def Rows (M : Int) (T W : Gen) : Gen := fun i => Pack M (T i) (W i)

variable {X Y : Nat → Prop} {C D : Family} {T W : Gen}
  {n i B : Nat} {M x y z u v : Int}

theorem pack_finite (c : Bounded C) (d : Bounded D) (M : Int) : Bounded (Pack M C D) := by
  obtain ⟨K,e⟩ := c
  obtain ⟨L,f⟩ := d
  refine ⟨K*M.natAbs+L,?_⟩
  rintro z ⟨x,y,p,q,rfl⟩
  have s := Int.natAbs_add_le (x*M) y
  rw [Int.natAbs_mul] at s
  exact Nat.le_trans s (Nat.add_le_add (Nat.mul_le_mul_right _ (e x p)) (f y q))

theorem pack_add (x y u v M : Int) :
    x*M+y+(u*M+v) = (x+u)*M+(y+v) := by
  rw [Int.add_mul]
  omega

theorem pack_fold :
    Fold (Pack M C D) i z ↔ Pack M (Fold C i) (Fold D i) z := by
  induction i generalizing z with
  | zero =>
    rw [Fold.zero_iff]
    constructor
    · rintro rfl
      exact ⟨0,0,Fold.zero _,Fold.zero _,by simp⟩
    · rintro ⟨x,y,p,q,rfl⟩
      simp [Fold.zero_iff.mp p,Fold.zero_iff.mp q]
  | succ n ih =>
    rw [Fold.succ_iff]
    constructor
    · rintro ⟨a,b,⟨x,y,c,d,rfl⟩,p,rfl⟩
      obtain ⟨u,v,f,g,rfl⟩ := ih.mp p
      exact ⟨x+u,y+v,Fold.succ_iff.mpr ⟨x,u,c,f,rfl⟩,
        Fold.succ_iff.mpr ⟨y,v,d,g,rfl⟩,pack_add x y u v M⟩
    · rintro ⟨x,y,f,g,rfl⟩
      obtain ⟨a,b,c,d,rfl⟩ := Fold.succ_iff.mp f
      obtain ⟨u,v,p,q,rfl⟩ := Fold.succ_iff.mp g
      exact ⟨a*M+u,b*M+v,⟨a,u,c,p,rfl⟩,
        ih.mpr ⟨b,v,d,q,rfl⟩,(pack_add a u b v M).symm⟩

theorem rows_closed (a : Compatible T) (b : Compatible W) (M : Int) :
    Compatible (Rows M T W) := by
  constructor
  · intro z
    constructor
    · rintro ⟨x,y,p,q,rfl⟩
      simp [(a.base x).mp p,(b.base y).mp q]
    · rintro rfl
      exact ⟨0,0,(a.base _).mpr rfl,(b.base _).mpr rfl,by simp⟩
  · rintro i j z w ⟨x,y,c,d,rfl⟩ ⟨u,v,f,g,rfl⟩
    exact ⟨x+u,y+v,a.plus _ _ _ _ c f,b.plus _ _ _ _ d g,pack_add x y u v M⟩

theorem decode (by' : y.natAbs ≤ B) (bv : v.natAbs ≤ B)
    (size : 2*B < M.natAbs) (e : x*M+y = u*M+v) : x = u ∧ y = v := by
  have lt := Int.natAbs_sub_le v y
  have eq : v-y = M*(x-u) := by rw [Int.mul_comm,Int.sub_mul]; omega
  have zero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨_,eq⟩
    (by omega : (v-y).natAbs < M.natAbs)
  have p := (Int.mul_eq_zero.mp (eq.symm.trans zero)).resolve_left (by omega)
  omega

theorem combine (s : Supports X C T) (t : Supports Y D W)
    (c : C 0) (d : D 0)
    (cap : ∀ i z, i ≤ n → W i z → z.natAbs ≤ B)
    (size : 2*B < M.natAbs) (late : ∀ i, n < i → X i ∧ Y i) :
    Supports (fun i => X i ∧ Y i) (Pack M C D) (Rows M T W) := by
  refine ⟨fun i => pack_finite (s.finite i) (t.finite i) M,
    rows_closed s.closed t.closed M,?_,?_⟩
  · intro z
    unfold Rows Pack
    simp only [s.core,t.core]
  · intro i pos
    constructor
    · intro good z
      rw [pack_fold]
      unfold Rows Pack
      simp only [(s.spec i pos).mp good.1,(t.spec i pos).mp good.2]
    · intro eq
      by_cases hi : n < i
      · exact late i hi
      have bound := cap i
      have small : i ≤ n := by omega
      have unpack : ∀ x y, T i x → W i y → Fold C i x ∧ Fold D i y := by
        intro x y tx wy
        have inside := (eq (x*M+y)).mp ⟨x,y,tx,wy,rfl⟩
        obtain ⟨u,v,f,g,e⟩ := pack_fold.mp inside
        obtain ⟨rfl,rfl⟩ := decode (bound y small wy) (bound v small (t.incl g)) size e
        exact ⟨f,g⟩
      have tx : T i 0 := s.incl (by simpa using Fold.repeat i c)
      have wy : W i 0 := t.incl (by simpa using Fold.repeat i d)
      exact ⟨(s.spec i pos).mpr (fun x => ⟨fun e => (unpack x 0 e wy).1,s.incl⟩),
        (t.spec i pos).mpr (fun y => ⟨fun e => (unpack 0 y tx e).2,t.incl⟩)⟩

/-- A single finite core, chosen independently of the requested pattern
    through n, realizes all patterns containing order one and all orders
    larger than n. -/
def Universal (n : Nat) (C : Family) : Prop :=
  Bounded C ∧ C 0 ∧ ∀ X : Nat → Prop, X 1 → (∀ i, n < i → X i) → ∃ T, Supports X C T

theorem universal_core (n : Nat) : ∃ C, Universal (n+1) C := by
  induction n with
  | zero =>
    let C : Family := fun z => z = 0
    have b : Bounded C := ⟨0,fun z e => by unfold C at e; omega⟩
    refine ⟨C,b,rfl,?_⟩
    intro X one tail
    refine ⟨Ordinary C,ordinary_finite b,ordinary_closed C,fun _ => Fold.one,?_⟩
    intro i pos
    refine ⟨fun _ _ => Iff.rfl,fun _ => ?_⟩
    by_cases e : i = 1
    · exact e.symm ▸ one
    · exact tail i (by omega)
  | succ n ih =>
    obtain ⟨C,c,c0,prior⟩ := ih
    let d := n+1+1
    have big : 2 ≤ d := by unfold d; omega
    have ends := digit_ends d
    have b := withOne_finite ends.bounded (by omega : 0 < d) (d+1)
    obtain ⟨B,cap⟩ := b.prefix d
    let M : Int := ↑(2*B+1)
    have size : 2*B < M.natAbs := by unfold M; rw [Int.natAbs_natCast]; omega
    have d0 := ends.left
    refine ⟨Pack M C (Digit d),pack_finite c ends.bounded M,⟨0,0,c0,d0,by simp⟩,?_⟩
    intro X one tail
    let Y := fun i => i = d ∨ X i
    let Z := fun i => i ≠ d ∨ X d
    have yp : ∀ i, n+1 < i → Y i := by
      intro i gt
      by_cases e : i = d
      · exact .inl e
      · exact .inr (tail i (by unfold d at e; omega))
    obtain ⟨T,s⟩ := prior Y (.inr one) yp
    obtain ⟨W,t,inc⟩ := digit_support big (X d)
    have ok : ∀ i, d < i → Y i ∧ Z i := fun i lt =>
      ⟨.inr (tail i lt),.inl (Nat.ne_of_gt lt)⟩
    have both := combine s t c0 d0 (fun i z le f => cap i z le (inc i z f)) size ok
    have exactX : (fun i => Y i ∧ Z i) = X := by
      funext i
      apply propext
      by_cases e : i = d
      · simp [Y,Z,e]
      · simp [Y,Z,e]
    exact ⟨Rows M T W, exactX ▸ both⟩

end


/-! ## Which spectra admit a nonempty finite intersection? -/
section

variable {X Y : Nat → Prop} {C : Family} {n : Nat}

/-- Truncate a spectrum just before n. Beyond that point choose a
    witness smaller than the minimum possible ordinary sum. -/
theorem truncate (b : Bounded C) (ne : ∃ z, C z) (pos : 2 ≤ n)
    (ach : Achieves C Y) (same : ∀ h, X h ↔ h < n ∧ Y h) : Achieves C X := by
  obtain ⟨a,u,e⟩ := endpoints b ne
  obtain ⟨v,cert⟩ := (finite_core_spectra b Y).mp ach
  let w := fun h : Nat => if h < n then v h else h*a-1
  apply (finite_core_spectra b X).mpr
  refine ⟨w,(same 1).mpr ⟨by omega,cert.1⟩,?_,?_⟩
  · intro i bi no impossible
    by_cases early : i < n
    · have bad : ¬ Y i := fun yes => no ((same i).mpr ⟨early,yes⟩)
      rw [show w i = v i by simp [w,early]] at impossible
      exact cert.2.1 i bi bad impossible
    · have low := (impossible.range e).1
      rw [show w i = i*a-1 by simp [w,early]] at low
      omega
  · rintro h gt yes z ⟨p,r⟩
    obtain ⟨lt,valid⟩ := (same h).mp yes
    have count : p ≠ 0 := fun zero => (Nat.ne_of_gt gt) (r.isNil zero).1
    apply cert.2.2 h gt valid z
    refine ⟨p,r.restrict ?_⟩
    rintro i y le (atom | ⟨bi,no,rfl⟩)
    · exact .inl atom
    · have early : i < n := by omega
      exact .inr ⟨bi, fun yi => no ((same i).mpr ⟨early,yi⟩),by simp [w,early]⟩

/-- The positive orders in X are finite, or their complement is finite. -/
def EventuallyConstant (X : Nat → Prop) : Prop :=
  (∃ n, ∀ k, n ≤ k → ¬ X k) ∨ (∃ n, ∀ k, n ≤ k → X k)

theorem finite_suffices (one : X 1) (event : EventuallyConstant X) :
    ∃ C, Bounded C ∧ (∃ z, C z) ∧ Achieves C X := by
  rcases event with ⟨n,last⟩ | ⟨n,tail⟩
  · obtain ⟨C,b,z,u⟩ := universal_core n
    let Y := fun h : Nat => X h ∨ n+2 ≤ h
    obtain ⟨_,s⟩ := u Y (.inl one) (fun _ gt => .inr gt)
    have ne : ∃ x, C x := ⟨0,z⟩
    refine ⟨C,b,ne,truncate b ne (by omega : 2 ≤ n+2) s.achieves ?_⟩
    intro h
    constructor
    · intro xh
      have lt : h < n := Nat.lt_of_not_ge (fun le => last h le xh)
      exact ⟨by omega,.inl xh⟩
    · rintro ⟨lt,ok | late⟩
      · exact ok
      · omega
  · obtain ⟨C,b,z,u⟩ := universal_core n
    obtain ⟨_,s⟩ := u X one (fun h gt => tail h (by omega))
    exact ⟨C,b,⟨0,z⟩,s.achieves⟩

/-- Exactly the finite and cofinite sets of positive integers containing
    1 have a realization with nonempty finite common intersection in ℤ. -/
theorem finite_intersection_iff (X : Nat → Prop) :
    (∃ C, Bounded C ∧ (∃ z, C z) ∧ SpectrumPossible C X) ↔
      X 1 ∧ EventuallyConstant X := by
  constructor
  · rintro ⟨C,b,ne,p⟩
    have r := (strengthen_decrease C X).mp p
    obtain ⟨_,_,a,eq⟩ := p
    exact ⟨(eq 1 (by decide)).mpr a.one,finite_or_cofinite b ne r⟩
  · rintro ⟨one,event⟩
    obtain ⟨C,b,ne,r⟩ := finite_suffices one event
    exact ⟨C,b,ne,(strengthen_decrease C X).mpr r⟩

end


/-- The exact finite-core statement with the original asymptotic
    decrease hypothesis. The set of valid integers above L has no gaps
    preceding later valid orders. The test uses only the orders 1,...,L. -/
theorem finite_classification {C : Family} {a b : Int} (e : Ends C a b)
    (X : Nat → Prop) :
    let L := max 2 (threshold a b)
    SpectrumPossible C X ↔ PrefixTail X L ∧ ∃ u, Tests C a b X L u := by
  exact (strengthen_decrease C X).trans
    (finite_recipe e (Nat.le_max_left _ _) (Nat.le_max_right _ _) X)

/-- Empty prescribed intersection, with asymptotic decrease. -/
theorem empty_classification (X : Nat → Prop) :
    SpectrumPossible (fun _ => False) X ↔
      X 1 ∧ ∀ i j, 0 < i → 0 < j → ¬ X i → ¬ X j → ¬ X (i+j) :=
  (strengthen_decrease _ X).trans (empty_core_spectra X)

#print axioms finite_intersection_iff
#print axioms universal_core
#print axioms local_realization
#print axioms arbitrary_core
#print axioms realization
#print axioms finite_classification
#print axioms empty_classification
#print axioms finite_or_cofinite
#print axioms implication_test
#print axioms downward_test
#print axioms first_failure

end SumIntersections
