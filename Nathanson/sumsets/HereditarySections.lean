import IntegerSections

/-!
The sections of one spectrum family run through *all* nonempty analytic
hereditary families. Here hereditary means closed under taking subsets.
The first parameter selects the fixed background of failures and the
second parameter varies only along a single arithmetic progression.
-/
set_option autoImplicit false
namespace IntegerEncoding
open ProductIntersections.Encoding
open ProductIntersections (code code_inj)
universe v

structure HereditaryAnalytic (P : Bits → Prop) : Prop where
  analytic : SpectrumAnalytic P
  empty : P (fun _ => False)
  smaller : ∀ V W, (∀ i, V i → W i) → P W → P V

theorem trace_class (B : Bits) : HereditaryAnalytic (Trace B) := by
  refine ⟨?_,⟨fun _ => 0,fun _ u => False.elim u⟩,?_⟩
  · refine ⟨fun x y => ∀ n, bits x n → ¬ B (num (cut y (n+1))),?_,fun _ => Iff.rfl⟩
    intro x y t
    obtain ⟨n,u⟩ := Classical.not_forall.mp t
    refine ⟨n+1,fun p q a b f => u ?_⟩
    intro g
    rw [cut_congr b]
    exact f n (by unfold bits at g ⊢; rwa [←a n (by omega)])
  · rintro V W sub ⟨x,f⟩
    exact ⟨x,fun n a => f n (sub n a)⟩

def pairSeq (x y : Baire) : Baire := fun i => code (x i) (y i)

noncomputable def unpair (n : Nat) : Nat × Nat := by
  classical
  exact if h : ∃ a b, code a b = n then (h.choose,h.choose_spec.choose) else (0,0)

theorem unpair_code (a b : Nat) : unpair (code a b) = (a,b) := by
  have e : ∃ m n, code m n = code a b := ⟨a,b,rfl⟩
  unfold unpair
  rw [dite_eq_left e]
  have u := code_inj e.choose_spec.choose_spec
  exact Prod.ext u.1 u.2

def forbidden (R : Baire → Baire → Prop) (j : Nat) :=
  ¬ ∃ n x y, j = num (cut (pairSeq x y) (n+1)) ∧ R x y ∧ bits x n

theorem prefix_at {R : Baire → Baire → Prop} {z : Baire} {n : Nat}
    (t : ¬ forbidden R (num (cut z (n+1)))) :
    ∃ x y, Agree (n+1) z (pairSeq x y) ∧ R x y ∧ bits x n := by
  obtain ⟨m,x,y,e,r,a⟩ := Classical.byContradiction t
  have f := num_injective e
  have g := congrArg List.length f
  simp only [length_cut] at g
  have k : m=n := by omega
  subst m
  exact ⟨x,y,agree_of_cut f,r,a⟩

theorem bounded_last {F : Bits} {N : Nat} (b : ∀ n, F n → n < N) :
    (∀ n, ¬ F n) ∨ ∃ m, F m ∧ ∀ n, F n → n ≤ m := by
  induction N with
  | zero => exact .inl (fun i e => Nat.not_lt_zero i (b i e))
  | succ N ih =>
    by_cases u : F N
    · exact .inr ⟨N,u,fun n f => by have := b n f; omega⟩
    apply ih
    intro n f
    have := b n f
    have ne : n ≠ N := fun e => u (e ▸ f)
    omega

theorem trace_representation {P : Bits → Prop} (p : HereditaryAnalytic P) :
    ∃ B, P = Trace B := by
  obtain ⟨R,c,e⟩ := p.analytic
  refine ⟨forbidden R,funext fun F => propext ?_⟩
  constructor
  · classical
    intro v
    let x : Baire := fun n => if F n then 1 else 0
    have eq : bits x=F := by funext n; apply propext; simp [bits,x]
    obtain ⟨y,r⟩ := (e x).mp (by change P (bits x); rw [eq]; exact v)
    exact ⟨pairSeq x y,fun n b g => g ⟨n,x,y,rfl,r,by rwa [eq]⟩⟩
  · rintro ⟨z,t⟩
    have a (n : Nat) (w : F n) := prefix_at (t n w)
    let x : Baire := fun i => (unpair (z i)).1
    let y : Baire := fun i => (unpair (z i)).2
    have contains (n : Nat) (w : F n) : bits x n := by
      obtain ⟨u,v,g,_,f⟩ := a n w
      unfold bits x
      rw [g n (by omega),pairSeq,unpair_code]
      exact f
    by_cases good : R x y
    · exact p.smaller F (bits x) contains ((e x).mpr ⟨y,good⟩)
    obtain ⟨N,avoid⟩ := c x y good
    have bound (n : Nat) (w : F n) : n < N := by
      apply Classical.byContradiction
      intro large
      obtain ⟨u,v,g,r,_⟩ := a n w
      refine avoid u v ?_ ?_ r
      · intro i l
        unfold x
        rw [g i (by omega),pairSeq,unpair_code]
      · intro i l
        unfold y
        rw [g i (by omega),pairSeq,unpair_code]
    rcases bounded_last bound with empty|⟨m,b,last⟩
    · exact p.smaller F (fun _ => False) empty p.empty
    obtain ⟨u,v,g,r,_⟩ := a m b
    refine p.smaller F (bits u) ?_ ((e u).mpr ⟨v,r⟩)
    intro i w
    have f := contains i w
    have l := last i w
    unfold bits x at f
    rw [g i (by omega),pairSeq,unpair_code] at f
    exact f

theorem hereditary_sections (P : Bits → Prop) :
    HereditaryAnalytic P ↔ ∃ B, ∀ F, P F ↔ ProductIntersections.InFamily addition core (orders B F) := by
  constructor
  · intro p
    obtain ⟨B,rfl⟩ := trace_representation p
    exact ⟨B,fun _ => (integers_six.trans section_test).symm⟩
  · rintro ⟨B,h⟩
    have w : P=Trace B := funext fun F => propext ((h F).trans (integers_six.trans section_test))
    rw [w]
    exact trace_class B

theorem hereditary_indexed {Q : Type v} (q : ProductIntersections.General.InfiniteType Q)
    (P : Bits → Prop) :
    HereditaryAnalytic P ↔
    ∃ B, ∀ F, P F ↔ ProductIntersections.General.InFamily Q addition core (orders B F) := by
  rw [hereditary_sections P]
  exact exists_congr fun _ => forall_congr' fun _ =>
    iff_congr Iff.rfl (integers_six.trans (integers_two q).symm)

#print axioms trace_representation
#print axioms hereditary_sections
#print axioms hereditary_indexed
end IntegerEncoding
