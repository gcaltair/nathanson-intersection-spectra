import OriginalFormulation
import DetectorNil
import FixedHard
import PolishBridge
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Index-cardinal bounds and the convention on empty members

Throughout, the members are allowed to repeat and their range must be
infinite. We give two independent bounds above which single-vertex tests
suffice. The first codes words over the core, the second codes only
outside letters of products chosen at failed orders.

We also determine exactly what changes in Problem 2 if one asks that
every member be nonempty. Only the all-positive spectrum at the empty
core can change.

The Sharp namespace computes the complete profiles of a semigroup based
on restrictions of functions. Paths derives simultaneous arbitrary index
thresholds. Joint uses a different rule to realize every nested pair
of predicates on the same continuous slice, even with a countable
complement and all positive even orders successful. Category proves
coanalytic completeness for a fixed example and uses the standard
mathlib topology in the simultaneous theorem.
-/
set_option autoImplicit false
namespace Nathanson.CardinalBounds
open ProductIntersections General
universe u v w
variable {S : Type u} {Q : Type v} {R : Type w} {C : Set S} {X : Set Nat}

theorem words_into [Infinite Q] (i : R ↪ Q) : Nonempty (List R ↪ Q) := by
  obtain ⟨e⟩ := Cardinal.eq.mp (Cardinal.mk_list_eq_mk Q)
  exact ⟨⟨e ∘ List.map i,e.injective.comp (List.map_injective_iff.mpr i.injective)⟩⟩

/-- The word formulation of Room is equivalent to the ordinary
cardinal comparison, with no assumption on the size of S relative to Q. -/
theorem room_iff [Infinite Q] :
    Room Q (fun z => z∈C) ↔ Nonempty (↥C ↪ Q) := by
  constructor
  · rintro ⟨f,j⟩
    exact ⟨⟨fun x => f [Sum.inl x],fun _ _ a => Sum.inl.inj (List.cons.inj (j a)).1⟩⟩
  rintro ⟨i⟩
  obtain ⟨g,s⟩ := split_index (infinite_iff.mpr (inferInstance : Infinite Q))
  let j : Q ⊕ Nat ↪ Q := ⟨_,Function.injective_surjInv s⟩
  obtain ⟨e⟩ := words_into ((i.sumMap (Function.Embedding.refl Nat)).trans j)
  exact ⟨e,e.injective⟩

def Fail (X : Set Nat) := {h : Nat | 0<h ∧ h∉X}

open Classical in
private noncomputable def external (C : Set S) (z : S) : Option (↥Cᶜ) :=
  if h : z∈C then none else some ⟨z,h⟩

private theorem outside_mem (L : List S) (z : ↥Cᶜ) :
    z ∈ L.filterMap (external C) ↔ z.val ∈ L := by
  constructor
  · intro m
    obtain ⟨y,b,a⟩ := List.mem_filterMap.mp m
    unfold external at a
    split at a
    · contradiction
    have e : y=z.val := congrArg Subtype.val (Option.some.inj a)
    exact e ▸ b
  intro b
  exact List.mem_filterMap.mpr ⟨_,b,by unfold external; rw [dite_eq_right z.property]⟩

private noncomputable def outsideCode (C : Set S) (X : Set Nat)
    (L : Nat → List S) (h : ↥(Fail X)) : List (↥Cᶜ) :=
  (L h).filterMap (external C)

private theorem pool_sub {L M : Nat → List S}
    (b : outsideCode C X L = outsideCode C X M) (z : S)
    (a : Pool (fun x => x∈C) (fun h => h∈X) L z) :
    Pool (fun x => x∈C) (fun h => h∈X) M z := by
  by_cases m : z∈C
  · exact Or.inl m
  obtain ⟨h,t,u⟩ := a.resolve_left m
  let y : ↥Cᶜ := ⟨z,m⟩
  have p : y ∈ outsideCode C X L ⟨h,t⟩ := (outside_mem (L h) y).mpr u
  rw [b] at p
  exact Or.inr ⟨h,t,(outside_mem (M h) y).mp p⟩

/-- A second sufficient bound. Code the outside support at every failed
order and assign one color to each distinct code. -/
theorem by_supports {op : Law S}
    (f : (↥(Fail X) → List (↥Cᶜ)) ↪ Q)
    (a : Separately op (fun x => x∈C) (fun h => h∈X))
    (o : (Set.univ \ C).Infinite) (u : 1∈X) :
    Colorable Q op (fun x => x∈C) (fun h => h∈X) := by
  obtain ⟨w,t,d⟩ := a
  obtain ⟨z,_,n⟩ := o.nonempty
  obtain ⟨L,s,_⟩ := d 1 z ⟨u,fun p => n (Word.one.mp p)⟩
  let V := Vertex op (fun x => x∈C) (fun h => h∈X)
  have pick (k : Nat) (x : S) : ∃ M, Selects op (fun h => h∈X) w M ∧
      (V k x → ¬ Word op (Pool (fun x => x∈C) (fun h => h∈X) M) k x) := by
    by_cases y : V k x
    · obtain ⟨M,g,r⟩ := d k x y
      exact ⟨M,g,fun _ => r⟩
    exact ⟨L,s,fun p => False.elim (y p)⟩
  let M k x := (pick k x).choose
  let color k x := f (outsideCode C X (M k x))
  refine ⟨w,t,color,?_⟩
  intro q
  by_cases b : ∃ k x, color k x=q
  · obtain ⟨k,x,rfl⟩ := b
    refine ⟨M k x,(pick k x).choose_spec.1,?_⟩
    intro j y v e r
    exact (pick j y).choose_spec.2 v (r.mono (pool_sub (f.injective e.symm)))
  exact ⟨L,s,fun k x _ e => False.elim (b ⟨k,x,e⟩)⟩

variable [Semigroup S] [Infinite Q]

theorem singleton_criterion
    (r : Nonempty (↥C ↪ Q) ∨ Nonempty ((↥(Fail X) → List (↥Cᶜ)) ↪ Q)) :
    X∈H Q C ↔ (Set.univ \ C).Infinite ∧ 0∉X ∧ 1∈X ∧
      NoSingleton (law S).op (fun z => z∈C) (fun h => h∈X) := by
  rw [Nathanson.problem_two,colors_by_obstructions,single_by_obstructions]
  refine ⟨fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.separate⟩,?_⟩
  rintro ⟨b,z,o,t⟩
  refine ⟨b,z,o,?_⟩
  rcases r with t₀ | t₁
  · exact t.colors (room_iff.mpr t₀) (by
      intro L
      obtain ⟨x,p,n⟩ := (unbounded_iff _).mpr b L
      exact ⟨x,p.2,n⟩) o
  exact by_supports (Classical.choice t₁) t b o

theorem core_bound (r : ↥C ↪ Q) :
    X∈H Q C ↔ (Set.univ \ C).Infinite ∧ 0∉X ∧ 1∈X ∧
      NoSingleton (law S).op (fun z => z∈C) (fun h => h∈X) :=
  singleton_criterion (Or.inl ⟨r⟩)

theorem outside_bound (r : (Nat → ↥Cᶜ) ↪ Q) :
    X∈H Q C ↔ (Set.univ \ C).Infinite ∧ 0∉X ∧ 1∈X ∧
      NoSingleton (law S).op (fun z => z∈C) (fun h => h∈X) := by
  by_cases b : (Set.univ \ C).Infinite
  · have : Infinite ↥Cᶜ := (show Cᶜ.Infinite from Set.Infinite.mono (fun z (p : z∈Set.univ \ C) => p.2) b).to_subtype
    obtain ⟨f⟩ := words_into (Function.Embedding.refl ↥Cᶜ)
    let j : (↥(Fail X) → List (↥Cᶜ)) ↪ Nat → List (↥Cᶜ) :=
      (Function.Embedding.subtype _).arrowCongrLeft
    exact singleton_criterion (Or.inr ⟨(j.trans f.arrowCongrRight).trans r⟩)
  exact ⟨fun a => False.elim (b (Nathanson.problem_two.mp a).1),fun a => False.elim (b a.1)⟩

theorem finite_outside_bound (r : ↥Cᶜ ↪ Q) (p : (Fail X).Finite) :
    X∈H Q C ↔ (Set.univ \ C).Infinite ∧ 0∉X ∧ 1∈X ∧
      NoSingleton (law S).op (fun z => z∈C) (fun h => h∈X) := by
  let _ : Fintype (Fail X) := p.fintype
  obtain ⟨a⟩ := words_into r
  obtain ⟨b⟩ := words_into a
  let e := (Fintype.equivFin ↥(Fail X)).symm
  let g (y : ↥(Fail X) → List (↥Cᶜ)) := List.ofFn (y ∘ e)
  have t : Function.Injective g := by
    intro y z t
    have f : y ∘ e = z ∘ e := List.ofFn_injective t
    funext h
    obtain ⟨j,rfl⟩ := e.surjective h
    exact congrFun f j
  exact singleton_criterion (Or.inr ⟨(⟨g,t⟩ : _ ↪ _).trans b⟩)

def Positive : Set Nat := {h | 0<h}

/-- The all-positive spectrum needs only the core and countably many
co-singletons. In particular, the outside letters need not embed into Q. -/
theorem top_data (Q : Type v) [Infinite Q] (b : (Set.univ \ C).Infinite) :
    ∃ (A : Q → Set S) (e : Nat ↪ S), (∀ n, e n∉C) ∧
      Set.range A = insert C (Set.range (fun n => ({e n} : Set S)ᶜ)) ∧
      (Set.range A).Infinite ∧ (⋂ q, A q)=C ∧ Spectrum A=Positive := by
  obtain ⟨a,j,t⟩ := inject_nat ((unbounded_iff _).mpr b)
  let e : Nat ↪ S := ⟨a,j⟩
  let T := fun n => ({e n} : Set S)ᶜ
  obtain ⟨g,m⟩ := split_index (infinite_iff.mpr (inferInstance : Infinite Q))
  let U : Q ⊕ Nat → Set S := Sum.elim (fun _ => C) T
  let A := U ∘ g
  have r : Set.range A = insert C (Set.range T) := by
    rw [show A=U ∘ g from rfl,m.range_comp U]
    ext B
    constructor
    · rintro ⟨q|n,rfl⟩
      · exact Or.inl rfl
      exact Or.inr ⟨n,rfl⟩
    rintro (rfl|⟨n,rfl⟩)
    · exact ⟨Sum.inl (Classical.arbitrary Q),rfl⟩
    exact ⟨Sum.inr n,rfl⟩
  have embed : Function.Injective T := by
    intro n k l
    apply e.injective
    by_contra y
    have h : e n∈T k := y
    rw [←l] at h
    exact h rfl
  have c (q : Q) : C⊆A q := by
    rcases r.subset (Set.mem_range_self q) with l|⟨k,y⟩
    · exact l.symm.subset
    rw [←y]
    exact fun z u (a : z=e k) => (show e k∉C from (t k).2) (a ▸ u)
  obtain ⟨q,d⟩ : C∈Set.range A := r.symm.subset (Or.inl rfl)
  have k : (⋂ i, A i)=C := Set.Subset.antisymm
    (fun _ h => d.subset (Set.mem_iInter.mp h q))
    (fun _ h => Set.mem_iInter.mpr fun i => c i h)
  refine ⟨A,e,fun n => (t n).2,r,(Set.infinite_range_of_injective embed).mono ?_,k,?_⟩
  · exact fun _ m => r.symm.subset (Or.inr m)
  apply Set.ext
  intro h
  refine ⟨fun u => u.1,fun u => ⟨u,?_⟩⟩
  rw [k]
  apply Set.Subset.antisymm
  · exact fun z w => Set.mem_iInter.mpr fun i =>
      (as_power _ _ _).mpr (((as_power _ _ _).mp w).mono fun _ y => c i y)
  intro z w
  rw [←d]
  exact Set.mem_iInter.mp w q

theorem top_iff : Positive∈H Q C ↔ (Set.univ \ C).Infinite := by
  refine ⟨fun p => (Nathanson.problem_two.mp p).1,?_⟩
  intro b
  obtain ⟨A,_,_,_,v,a,s⟩ := top_data Q b
  exact ⟨A,v,a,s⟩

/-- Problem 2 under the additional requirement of nonempty members. -/
def Hne (Q : Type v) (C : Set S) : Set (Set Nat) :=
  {X | ∃ A : Q → Set S, (Set.range A).Infinite ∧ (∀ q, (A q).Nonempty) ∧
     (⋂ q, A q)=C ∧ Spectrum A=X}

omit [Infinite Q] in
theorem forget_members (p : X∈Hne Q C) : X∈H Q C := by
  obtain ⟨A,v,_,c,e⟩ := p
  exact ⟨A,v,c,e⟩

omit [Infinite Q] in
theorem failed_nonempty {A : Q → Set S} {h : Nat}
    (p : 0<h) (n : h∉Spectrum A) (q : Q) : (A q).Nonempty := by
  have r := (data_iff (C:=⋂ q, A q) (X:=Spectrum A) A).mp ⟨rfl,rfl⟩
  obtain ⟨_,_,f⟩ := r.bad (h:=h) ⟨p,n⟩
  obtain ⟨_,_,⟨x,L,rfl,_⟩,g⟩ := f q
  exact ⟨x,g x List.mem_cons_self⟩

/-- Diag x n is the product of n+1 copies of x. No identity is assumed. -/
def Diag (x : S) : Nat → S
| 0 => x
| n+1 => Diag x n * x

def Nonconstant (S : Type u) [Semigroup S] :=
  ∀ n : Nat, ∃ x y : S, Diag x n ≠ Diag y n

theorem power_singleton (x : S) (n : Nat) :
    power ({x} : Set S) (n+1) = {Diag x n} := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext z
    rw [power,ih,Set.mem_mul]
    simp [Diag,eq_comm]

theorem power_empty (S : Type u) [Semigroup S] (h : Nat) :
    power (∅ : Set S) h=∅ := by
  ext z
  rw [as_power]
  refine ⟨?_,fun p => False.elim p⟩
  rintro ⟨_,_,⟨x,L,rfl,_⟩,g⟩
  exact g x List.mem_cons_self

theorem all_singletons (Q : Type v) [Infinite Q] [Infinite S] (t : Nonconstant S) :
    ∃ A : Q → Set S, (∀ q, ∃ x, A q={x}) ∧ (Set.range A).Infinite ∧
      (⋂ q, A q)=∅ ∧ Spectrum A=Positive := by
  let e := Infinite.natEmbedding S
  have b (n : Nat) : ∃ y, Diag (e 0) n ≠ Diag y n := by
    obtain ⟨x,y,h⟩ := t n
    by_cases g : Diag (e 0) n = Diag x n
    · exact ⟨y,g.symm ▸ h⟩
    exact ⟨x,g⟩
  obtain ⟨g,v⟩ := split_index (infinite_iff.mpr (inferInstance : Infinite Q))
  let i : Q → Nat := Function.invFun (Infinite.natEmbedding Q)
  have onto : Function.Surjective i :=
    Function.invFun_surjective (Infinite.natEmbedding Q).injective
  let a := Sum.elim (fun q => e (i q)) (fun n => (b n).choose)
  let A := fun q => ({a (g q)} : Set S)
  have left (n : Nat) : ∃ q, A q={e n} := by
    obtain ⟨j,rfl⟩ := onto n
    obtain ⟨q,l⟩ := v (Sum.inl j)
    exact ⟨q,by rw [show A q={a (g q)} from rfl,l]; rfl⟩
  have keep : (Set.range A).Infinite := by
    have d : Function.Injective (fun n => ({e n} : Set S)) :=
      Set.singleton_injective.comp e.injective
    apply Set.Infinite.mono _ (Set.infinite_range_of_injective d)
    rintro _ ⟨n,rfl⟩
    exact left n
  have vanish (n : Nat) : (⋂ q, power (A q) (n+1))=∅ := by
    ext x
    refine ⟨fun p => ?_,fun p => False.elim p⟩
    obtain ⟨q,c⟩ := left 0
    obtain ⟨j,l⟩ := v (Sum.inr n)
    have k : A j={(b n).choose} := by rw [show A j={a (g j)} from rfl,l]; rfl
    have u := Set.mem_iInter.mp p q
    have w := Set.mem_iInter.mp p j
    rw [c,power_singleton] at u
    rw [k,power_singleton] at w
    exact False.elim ((b n).choose_spec
      ((Set.mem_singleton_iff.mp u).symm.trans (Set.mem_singleton_iff.mp w)))
  have empty : (⋂ q, A q)=∅ := vanish 0
  refine ⟨A,fun _ => ⟨_,rfl⟩,keep,empty,Set.ext fun h => ?_⟩
  refine ⟨fun p => p.1,fun p => ⟨p,?_⟩⟩
  rw [empty,power_empty]
  cases h with
  | zero => exact False.elim (Nat.lt_irrefl _ p)
  | succ n => exact (vanish n).symm

theorem top_empty_iff :
    Positive∈Hne Q (∅ : Set S) ↔ Infinite S ∧ Nonconstant S := by
  constructor
  · intro w
    have : Infinite S := Set.infinite_univ_iff.mp
      (Set.Infinite.mono (Set.subset_univ _) (top_iff.mp (forget_members w)))
    obtain ⟨A,_,ne,r,s⟩ := w
    refine ⟨this,?_⟩
    intro n
    have p : n+1∈Spectrum A := s.symm.subset (Nat.succ_pos _)
    have k := p.2
    rw [r,power_empty] at k
    by_contra g
    let x := Infinite.natEmbedding S 0
    have u : Diag x n ∈ ⋂ q, power (A q) (n+1) := by
      apply Set.mem_iInter.mpr
      intro q
      obtain ⟨y,t⟩ := ne q
      have e : Diag x n = Diag y n := Classical.byContradiction fun a => g ⟨x,y,a⟩
      have a : Diag x n ∈ power ({y} : Set S) (n+1) := by
        rw [power_singleton]
        exact e
      exact (as_power _ _ _).mpr (((as_power _ _ _).mp a).mono
        fun z (l : z=y) => l.symm ▸ t)
    rw [←k] at u
    exact u
  rintro ⟨i,t⟩
  obtain ⟨A,s,v,b,a⟩ := all_singletons Q t
  refine ⟨A,v,?_,b,a⟩
  intro q
  obtain ⟨x,r⟩ := s q
  exact ⟨x,r.symm.subset rfl⟩

/-- Exact comparison. The extra condition can matter only at the empty
core and the spectrum of all positive orders. -/
theorem nonempty_iff :
    X ∈ Hne Q C ↔ X ∈ H Q C ∧ (C=∅ → X=Positive → Nonconstant S) := by
  constructor
  · intro p
    refine ⟨forget_members p,?_⟩
    rintro rfl rfl
    exact (top_empty_iff.mp p).2
  rintro ⟨w,v⟩
  by_cases b : C=∅ ∧ X=Positive
  · obtain ⟨rfl,rfl⟩ := b
    exact top_empty_iff.mpr ⟨Set.infinite_univ_iff.mp
      (Set.Infinite.mono (Set.subset_univ _) (top_iff.mp w)),v rfl rfl⟩
  obtain ⟨A,i,h,rfl⟩ := w
  refine ⟨A,i,?_,h,rfl⟩
  intro q
  by_contra f
  apply b
  constructor
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro z m
    exact f ⟨z,Set.mem_iInter.mp (h.symm.subset m) q⟩
  apply Set.ext
  intro k
  exact ⟨fun u => u.1,fun p => Classical.byContradiction fun e => f (failed_nonempty p e q)⟩

/-- The version of the word-obstruction theorem with members required
to be nonempty. -/
theorem problem_two_nonempty :
    X ∈ Hne Q C ↔ (Set.univ \ C).Infinite ∧ 0∉X ∧ 1∈X ∧
      AdmitsColors Q (law S).op (fun z => z∈C) (fun h => h∈X) ∧
      (C=∅ → X=Positive → Nonconstant S) := by
  rw [nonempty_iff,Nathanson.problem_two]
  simp only [and_assoc]

omit [Semigroup S] in
/-- No extra nonempty condition is needed for Problem 6. -/
theorem chain_has_members {A : Nat → Set S} (d : Chain A) (n : Nat) : (A n).Nonempty :=
  ((chain_iff A).mp d).1 n

#print axioms room_iff
#print axioms singleton_criterion
#print axioms core_bound
#print axioms outside_bound
#print axioms finite_outside_bound
#print axioms top_data
#print axioms top_iff
#print axioms failed_nonempty
#print axioms all_singletons
#print axioms top_empty_iff
#print axioms nonempty_iff
#print axioms problem_two_nonempty
#print axioms chain_has_members

end Nathanson.CardinalBounds

/-!
## Sharpness and a family of exact cardinal profiles

Each row n has a set I of outside letters. A family R of functions Nat → I
tests whether all the letters in a member lie on one particular graph.
Order 2 succeeds precisely when each test has some such member. Each
failure n+3 requires meeting row n in every member. Thus the essential
cardinal at order 2 is the number of distinct restrictions of R to
the failed rows. The same fixed semigroup and core work for all X and Q.
-/
namespace Nathanson.CardinalBounds.Sharp
open ProductIntersections Detector
universe v
variable {I : Type} {Q : Type v} {R : Set (Nat → I)} {X : Set Nat}

def levels (X : Set Nat) : Set Nat := {n | n+3∉X}

def restrict (R : Set (Nat → I)) (X : Set Nat) (f : ↥R) (n : ↥(levels X)) := f.val n

def tags (R : Set (Nat → I)) (X : Set Nat) := Set.range (restrict R X)

def apart (R : Set (Nat → I)) := ∃ f g : ↥R, ∀ n, f.val n ≠ g.val n

def tests (R : Set (Nat → I)) : Rules (Nat × I) ↥R where
  single
  | 0, f, v => v.2 ≠ f.val v.1
  | n+1, _, v => n = v.1
  pair _ _ _ _ := False
  unique _ _ _ _ h := False.elim h

abbrev Space (R : Set (Nat → I)) := Item (tests R)
abbrev Core (R : Set (Nat → I)) := core (tests R)

theorem outside (R : Set (Nat → I)) : Nonempty ((Nat × I) ≃ ↥(Core R)ᶜ) := by
  let e : Nat × I → ↥(Core R)ᶜ := fun v => ⟨.raw (.atom v) [],no_atom _ _⟩
  refine ⟨Equiv.ofBijective e ⟨?_,?_⟩⟩
  · intro a b t
    have g := congrArg Subtype.val t
    exact Token.atom.inj (Item.raw.inj g).1
  rintro ⟨z,d⟩
  have h : ∃ v, z=Item.raw (.atom v) [] := by
    by_contra m
    exact d (fun v e => m ⟨v,e⟩)
  obtain ⟨v,rfl⟩ := h
  exact ⟨v,rfl⟩

theorem unbounded (R : Set (Nat → I)) [Nonempty I] : (Set.univ \ Core R).Infinite := by
  let x := Classical.arbitrary I
  let e := fun n : Nat => (Item.raw (.atom (n,x)) [] : Space R)
  have j : Function.Injective e := fun _ _ t => congrArg Prod.fst (Token.atom.inj (Item.raw.inj t).1)
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective j)
  rintro _ ⟨n,rfl⟩
  exact ⟨trivial,no_atom _ _⟩

theorem properties (R : Set (Nat → I)) :
    RepetitionZero (Item.dead : Space R) ∧ ∀ x y : Space R, x*y ∈ Core R :=
  ⟨repeated (fun _ _ _ _ t => False.elim t),all_products⟩

variable {A : Q → Set (Space R)}

theorem second [Nonempty Q] (d : (⋂ q, A q)=Core R) :
    2∈Spectrum A ↔ ∀ f : ↥R, ∃ q, ∀ v∈pool (A q), v.2=f.val v.1 := by
  have h := failure (Classical.arbitrary Q) d 0
  constructor
  · intro p f
    by_contra t
    apply h.mpr _ p
    refine ⟨f,fun q => Or.inl ?_⟩
    by_contra u
    exact t ⟨q,fun v l => Classical.byContradiction fun n => u ⟨v,l,n⟩⟩
  intro p
  by_contra m
  obtain ⟨f,g⟩ := h.mp m
  obtain ⟨q,c⟩ := p f
  rcases g q with ⟨v,b,u⟩|⟨_,_,_,_,u⟩
  · exact u (c v b)
  exact u

theorem higher [Nonempty Q] (e : ↥R) (d : (⋂ q, A q)=Core R) (n : Nat) :
    n+3∉Spectrum A ↔ ∀ q, ∃ i : I, (n,i)∈pool (A q) := by
  rw [failure (Classical.arbitrary Q) d (n+1)]
  constructor
  · rintro ⟨f,u⟩ q
    rcases u q with ⟨⟨k,i⟩,b,m⟩|⟨_,_,_,_,m⟩
    · change n=k at m
      exact ⟨i,m.symm ▸ b⟩
    exact False.elim m
  intro v
  refine ⟨e,fun q => Or.inl ?_⟩
  obtain ⟨i,b⟩ := v q
  exact ⟨(n,i),b,rfl⟩

theorem index_needed [Nonempty Q] (d : (⋂ q, A q)=Core R) (e : Spectrum A=X)
    (t : 2∈X) : Nonempty (↥(tags R X) ↪ Q) := by
  let f (y : ↥(tags R X)) := y.property.choose
  have s (y : ↥(tags R X)) := (second d).mp (e.symm.subset t) (f y)
  refine ⟨⟨fun y => (s y).choose,?_⟩⟩
  intro y z r
  apply Subtype.ext
  rw [← y.property.choose_spec,← z.property.choose_spec]
  funext n
  obtain ⟨i,b⟩ := (higher (f y) d n.val).mp
    (fun l => n.property (e.subset l)) (s y).choose
  have l := (s y).choose_spec _ b
  change (s y).choose=(s z).choose at r
  rw [r] at b
  exact l.symm.trans ((s z).choose_spec _ b)

theorem empty_pool {U : Q → Set (Nat × I)}
    (m : ∀ v, ¬∀ q, v∈U q) (R : Set (Nat → I)) :
    (⋂ q, enlarge (tests R) (U q))=Core R := by
  apply Set.Subset.antisymm
  · intro x y v t
    apply m v
    intro q
    rw [←pool_enlarge (tests R) (U q)]
    subst x; exact Set.mem_iInter.mp y q
  exact fun _ p => Set.mem_iInter.mpr fun _ => Or.inl p

theorem spectrum_equal (e : 2∈Spectrum A ↔ 2∈X)
    (g : ∀ n, n+3∉Spectrum A ↔ n∈levels X) (zero : 0∉X) (one : 1∈X) :
    Spectrum A=X := by
  ext h
  match h with
  | 0 => exact iff_of_false (fun t => Nat.lt_irrefl _ t.1) zero
  | 1 => exact iff_of_true ⟨by decide,rfl⟩ one
  | 2 => exact e
  | n+3 => exact not_iff_not.mp (g n)

theorem no_second {L : Nat → Set (Space R)} (a : apart R) (d : Chain L)
    (c : (⋂ i, L i)=Core R) : 2∉Spectrum L := by
  obtain ⟨f,g,p⟩ := a
  intro t
  obtain ⟨i,l⟩ := (second c).mp t f
  obtain ⟨j,m⟩ := (second c).mp t g
  have dec := (original_chain.mp ((chain_iff L).mp d)).1
  obtain ⟨k,h,x,u,v⟩ := (original_chain.mp ((chain_iff L).mp d)).2 (i+j)
  have e : ¬x∈Core R := fun w => v (contains_core c _ w)
  obtain ⟨z,rfl⟩ : ∃ z, x=Item.raw (.atom z) [] := by
    by_contra q
    exact e (fun z r => q ⟨z,r⟩)
  have b : z∈pool (L i) := dec i k (by omega) _ u
  have y : z∈pool (L j) := dec j k (by omega) _ u
  exact p z.1 ((l z b).symm.trans (m z y))

/-- For order 2 choose one member per distinct restriction, then
augment the family to infinite range without changing its spectrum. -/
theorem graph_family [Infinite Q] (a : apart R) (z : 0∉X) (o : 1∈X) (t : 2∈X)
    (j : ↥(tags R X) ↪ Q) : X∈H Q (Core R) := by
  obtain ⟨f,g,l⟩ := a
  let _ : Nonempty (tags R X) := ⟨⟨_,Set.mem_range_self f⟩⟩
  let p : Q → ↥(tags R X) := Function.invFun j
  have s : Function.Surjective p := Function.invFun_surjective j.injective
  let U (q : Q) : Set (Nat × I) := {v | ∃ h : v.1∈levels X, v.2=(p q).val ⟨v.1,h⟩}
  let B (q : Q) := enlarge (tests R) (U q)
  have b (q : Q) : pool (B q)=U q := pool_enlarge _ _
  have matchf (i : ↥R) : ∃ q, ∀ v∈U q, v.2=i.val v.1 := by
    obtain ⟨q,h⟩ := s ⟨restrict R X i,Set.mem_range_self i⟩
    refine ⟨q,?_⟩
    rintro v ⟨m,y⟩
    rw [h] at y
    exact y
  have c : (⋂ q, B q)=Core R := by
    apply empty_pool
    intro v w
    obtain ⟨i,u⟩ := matchf f
    obtain ⟨k,v'⟩ := matchf g
    exact l v.1 ((u _ (w i)).symm.trans (v' _ (w k)))
  have v : Spectrum B=X := by
    apply spectrum_equal _ _ z o
    · rw [second c]
      simp only [b]
      exact iff_of_true matchf t
    intro n
    rw [higher f c]
    simp only [b]
    refine ⟨fun h => ?_,fun m q => ⟨(p q).val ⟨n,m⟩,m,rfl⟩⟩
    obtain ⟨_,m,_⟩ := h (Classical.arbitrary Q)
    exact m
  rw [two_iff]
  apply ((data_iff B).mp ⟨c,v⟩).extend (infinite_iff.mpr inferInstance)
  let _ : Nonempty I := ⟨f.val 0⟩
  intro L
  obtain ⟨x,h,n⟩ := ((unbounded_iff _).mpr (unbounded R)) L
  exact ⟨x,h.2,n⟩

/-- Visit every failed row infinitely often and every other row at most
once. A fresh second coordinate is used on each visit. -/
theorem decreasing [Infinite I] (a : apart R) (z : 0∉X) (o : 1∈X) (t : 2∉X) :
    X∈Hstar (Core R) := by
  classical
  let e := Infinite.natEmbedding I
  let visit (k : Nat) := if task k∈levels X then task k else k
  let v (k : Nat) := (visit k,e k)
  have j : Function.Injective v := fun _ _ r => e.injective (congrArg Prod.snd r)
  let U (n : Nat) : Set (Nat × I) := {x | ∃ k, n≤k ∧ v k=x}
  let B (n : Nat) := enlarge (tests R) (U n)
  have b (n : Nat) : pool (B n)=U n := pool_enlarge _ _
  have c : (⋂ q, B q)=Core R := by
    apply empty_pool
    intro x w
    obtain ⟨k,_,rfl⟩ := w 0
    obtain ⟨i,q,h⟩ := w (k+1)
    have := j h
    omega
  have d : Chain B := by
    refine ⟨?_,(change_iff _).mpr (fun i => ⟨i,le_refl _,?_⟩)⟩
    · rintro n x (s|⟨y,⟨k,l,r⟩,p⟩)
      · exact Or.inl s
      exact Or.inr ⟨y,⟨k,by omega,r⟩,p⟩
    intro r
    have w : v i∈pool (B (i+1)) := by rw [r,b]; exact ⟨i,le_refl _,rfl⟩
    rw [b] at w
    obtain ⟨k,l,h⟩ := w
    have := j h
    omega
  refine ⟨B,d,c,spectrum_equal (iff_of_false (no_second a d c) t) ?_ z o⟩
  obtain ⟨f,_,_⟩ := a
  intro n
  rw [higher f c]
  simp only [b]
  constructor
  · intro s
    obtain ⟨i,k,h,p⟩ := s (n+1)
    have k' : visit k=n := congrArg Prod.fst p
    unfold visit at k'
    split at k'
    next m => exact k' ▸ m
    next => omega
  intro u q
  obtain ⟨k,y,r⟩ := scheduled n q
  exact ⟨e k,k,y,by simp only [v,visit,r,ite_eq_left u]⟩

theorem chain_profile [Infinite I] (a : apart R) :
    X ∈ Hstar (Core R) ↔ 0∉X ∧ 1∈X ∧ 2∉X := by
  refine ⟨?_,fun t => decreasing a t.1 t.2.1 t.2.2⟩
  rintro ⟨A,d,c,rfl⟩
  exact ⟨fun p => Nat.lt_irrefl _ p.1,⟨by decide,rfl⟩,no_second a d c⟩

theorem index_profile [Infinite Q] [Infinite I] (a : apart R) :
    X ∈ H Q (Core R) ↔ 0∉X ∧ 1∈X ∧ (2∈X → Nonempty (↥(tags R X) ↪ Q)) := by
  constructor
  · rintro ⟨A,_,c,rfl⟩
    exact ⟨fun p => Nat.lt_irrefl _ p.1,⟨by decide,rfl⟩,index_needed c rfl⟩
  rintro ⟨z,o,b⟩
  by_cases t : 2∈X
  · exact graph_family a z o t (Classical.choice (b t))
  obtain ⟨A,d,c,s⟩ := decreasing a z o t
  have h := ((chain_iff A).mp d).2.1
  have m := Function.invFun_surjective (Infinite.natEmbedding Q).injective
  rw [two_iff]
  exact ⟨_,General.Varies.pull h _ m,((data_iff A).mp ⟨c,s⟩).pull _ m⟩

abbrev Universal (I : Type) := (Set.univ : Set (Nat → I))

theorem opposite (I : Type) [Infinite I] : apart (Universal I) := by
  obtain ⟨x,y,d⟩ := exists_pair_ne I
  exact ⟨⟨fun _ => x,trivial⟩,⟨fun _ => y,trivial⟩,fun _ => d⟩

theorem univ_tags (I : Type) [Infinite I] (X : Set Nat) :
    tags (Universal I) X=Set.univ := by
  ext f
  refine ⟨fun _ => trivial,fun _ => ?_⟩
  let g (n : Nat) := Function.extend (Subtype.val : ↥(levels X) → Nat)
    f (fun _ => Classical.arbitrary I) n
  exact ⟨⟨g,trivial⟩,funext fun n => (Subtype.val_injective (p:=fun k => k∈levels X)).extend_apply f (fun _ => Classical.arbitrary I) n⟩

/-- For a single fixed core with outside set Nat × I, all powers of
the index threshold are obtained by varying the failed orders. -/
theorem full_profile (I : Type) [Infinite I] [Infinite Q] :
    X ∈ H Q (Core (Universal I)) ↔
      0∉X ∧ 1∈X ∧ (2∈X → Nonempty ((↥(levels X) → I) ↪ Q)) := by
  rw [index_profile (opposite I),univ_tags]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  have e := Equiv.Set.univ (↥(levels X) → I)
  exact ⟨fun p t => ⟨e.symm.toEmbedding.trans (Classical.choice (p t))⟩,
    fun p t => ⟨e.toEmbedding.trans (Classical.choice (p t))⟩⟩

theorem one_two_threshold (I : Type) [Infinite I] [Infinite Q] :
    ({1,2} : Set Nat) ∈ H Q (Core (Universal I)) ↔ Nonempty ((Nat → I) ↪ Q) := by
  have k : levels {1,2}=Set.univ := by ext n; simp [levels]
  rw [full_profile,k]
  have e := (Equiv.Set.univ Nat).arrowCongr (Equiv.refl I)
  exact ⟨fun p => ⟨e.symm.toEmbedding.trans (Classical.choice (p.2.2 (by simp)))⟩,
    fun p => ⟨by simp,by simp,fun _ => ⟨e.toEmbedding.trans (Classical.choice p)⟩⟩⟩

theorem no_nat {T : Type} [Infinite T] : ¬Nonempty ((T → Nat) ↪ Nat) := by
  rintro ⟨e⟩
  let f : (Nat → Nat) ↪ Nat := (Infinite.natEmbedding T).arrowCongrLeft.trans e
  obtain ⟨n,h⟩ := Function.invFun_surjective f.injective (fun x => Function.invFun f x x + 1)
  exact Nat.succ_ne_self _ (congrFun h n).symm

theorem countable_profile :
    X ∈ H Nat (Core (Universal Nat)) ↔
      0∉X ∧ 1∈X ∧ (2∈X → (levels X).Finite) := by
  rw [full_profile]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro p t
    by_contra h
    have : Infinite ↥(levels X) := (show (levels X).Infinite from h).to_subtype
    exact no_nat (p t)
  intro p t
  let _ : Fintype (levels X) := (p t).fintype
  let e := (Fintype.equivFin ↥(levels X)).symm
  let g (y : ↥(levels X) → Nat) := List.ofFn (y ∘ e)
  obtain ⟨a⟩ := words_into (Function.Embedding.refl Nat)
  refine ⟨(⟨g,?_⟩ : _ ↪ _).trans a⟩
  intro y z h
  have f : y ∘ e = z ∘ e := List.ofFn_injective h
  funext k
  obtain ⟨j,rfl⟩ := e.surjective k
  exact congrFun f j

/-- A countable outside set does not suffice for the single-vertex
criterion, even when every repeated letter is annihilated. -/
theorem obstruction_is_genuine :
    let C := Core (Universal Nat)
    Nonempty (↥Cᶜ ↪ Nat) ∧
    General.NoSingleton (law (Space (Universal Nat))).op (fun z => z∈C)
      (fun h => h∈({1,2}:Set Nat)) ∧
    ({1,2} : Set Nat) ∉ H Nat C := by
  dsimp only
  obtain ⟨e⟩ := outside (Universal Nat)
  obtain ⟨j,p⟩ := Countable.exists_injective_nat (Nat × Nat)
  have v := (one_two_threshold Nat (Q:=Nat → Nat)).mpr ⟨Function.Embedding.refl _⟩
  have n := (Nathanson.problem_two.mp v).2.2.2
  exact ⟨⟨e.symm.toEmbedding.trans ⟨j,p⟩⟩,
    General.single_by_obstructions.mpr (General.colors_by_obstructions.mp n).separate,
    fun w => no_nat ((one_two_threshold Nat).mp w)⟩

#print axioms properties
#print axioms outside
#print axioms chain_profile
#print axioms index_profile
#print axioms full_profile
#print axioms one_two_threshold
#print axioms countable_profile
#print axioms obstruction_is_genuine
end Nathanson.CardinalBounds.Sharp

/-!
## Realizing arbitrary thresholds on one fixed family of targets

Paths have pairwise finite overlap. Restriction to a chosen path reads
the prescribed labels for that path plus countably many other labels.
The resulting semigroup has a countable set of outside letters. Its
core is not assumed countable. The test of order 2 alone distinguishes
the index cardinals, with all positive even orders in the targets.
-/
namespace Nathanson.CardinalBounds.Paths
open ProductIntersections Encoding Sharp
universe v
variable {Q : Type v} {x y : Baire}

def node (x : Baire) (n : Nat) := 2*num (cut x n)

def spectrum (x : Baire) : Set Nat :=
  {h | 0<h ∧ ¬∃ n, h=node x n+3}

theorem node_data {n m : Nat} (p : node x n=node y m) :
    n=m ∧ Agree n x y := by
  unfold node at p
  have e := num_injective (show num (cut x n) = num (cut y m) by omega)
  have g : n=m := by simpa only [length_cut] using congrArg List.length e
  subst m
  exact ⟨rfl,agree_of_cut e⟩

theorem legal (x : Baire) :
    0∉spectrum x ∧ 1∈spectrum x ∧ 2∈spectrum x ∧ ∀ k, 0<k → 2*k∈spectrum x := by
  unfold spectrum node
  simp only [Set.mem_ofPred_eq]
  refine ⟨by omega,⟨by omega,?_⟩,⟨by omega,?_⟩,fun k h => ⟨by omega,?_⟩⟩ <;>
    rintro ⟨_,e⟩ <;> omega

theorem continuous (h : Nat) (x y : Baire) (b : Agree h x y) :
    h∈spectrum x ↔ h∈spectrum y := by
  have p (u w : Baire) (e : Agree h u w) (s : ∃ n, h=node u n+3) :
      ∃ n, h=node w n+3 := by
    obtain ⟨n,t⟩ := s
    have l := num_bound (cut u n)
    rw [length_cut] at l
    have k : n≤h := by unfold node at t; omega
    refine ⟨n,?_⟩
    unfold node
    rw [←cut_congr (e.short k)]
    exact t
  exact and_congr_right fun _ => not_congr ⟨p x y b,p y x fun i m => (b i m).symm⟩

theorem pos (x : Baire) (n : Nat) : node x n ∈ levels (spectrum x) :=
  fun h => h.2 ⟨n,rfl⟩

theorem on_path (x : Baire) (m : ↥(levels (spectrum x))) : ∃ n, m.val=node x n := by
  by_contra h
  apply m.property
  refine ⟨by omega,?_⟩
  rintro ⟨n,e⟩
  exact h ⟨n,by omega⟩

theorem injective : Function.Injective spectrum := by
  intro x y h
  funext i
  have u := pos x (i+1)
  rw [h] at u
  obtain ⟨m,t⟩ := on_path y ⟨_,u⟩
  exact (node_data t).2 i (Nat.lt_succ_self _)

open Classical in
noncomputable def label (x w : Baire) : Baire := fun m =>
  if p : ∃ n, node x n=m then w p.choose else 0

theorem read_label (x w : Baire) (n : Nat) :
    label x w (node x n) = w n := by
  have h : ∃ m, node x m=node x n := ⟨n,rfl⟩
  rw [label,dite_eq_left h,(node_data h.choose_spec).1]

theorem short_label (d : x≠y) (w : Baire) :
    ∃ L : List Nat, (fun n => label y w (node x n)) = ev L := by
  obtain ⟨i,t⟩ := Classical.not_forall.mp (fun h => d (funext h))
  refine ⟨cut (fun n => label y w (node x n)) (i+1),?_⟩
  funext k
  by_cases a : k < i+1
  · exact (ev_cut (fun n => label y w (node x n)) a).symm
  have n : ¬∃ m, node y m = node x k := by
    rintro ⟨m,p⟩
    exact t ((node_data p.symm).2 i (by omega))
  unfold ev
  rw [List.getElem?_eq_none (by rw [length_cut]; omega),label,dite_eq_right n]
  rfl

def library (W : Baire → Set Baire) : Set Baire :=
  {f | f = (fun _ => 0) ∨ f = (fun _ => 1) ∨ ∃ x, ∃ w∈W x, f=label x w}

theorem separated (W : Baire → Set Baire) : apart (library W) :=
  ⟨⟨_,Or.inl rfl⟩,⟨_,Or.inr (Or.inl rfl)⟩,fun _ => Nat.zero_ne_one⟩

abbrev Book (W : Baire → Set Baire) (x : Baire) := ↥(tags (library W) (spectrum x))

def read {W : Baire → Set Baire} {x : Baire} (t : Book W x) : Baire :=
  fun n => t.val ⟨node x n,pos x n⟩

theorem read_injective {W : Baire → Set Baire} {x : Baire} :
    Function.Injective (read (W:=W) (x:=x)) := by
  intro f g e
  apply Subtype.ext
  funext m
  obtain ⟨n,q⟩ := on_path x m
  rw [show m=⟨node x n,pos x n⟩ from Subtype.ext q]
  exact congrFun e n

theorem contains (W : Baire → Set Baire) (x : Baire) :
    Nonempty (↥(W x) ↪ Book W x) := by
  let c (w : ↥(W x)) : ↥(library W) :=
    ⟨label x w,Or.inr (Or.inr ⟨x,w,w.property,rfl⟩)⟩
  let k (w : ↥(W x)) : Book W x := ⟨_,Set.mem_range_self (c w)⟩
  have p (w : ↥(W x)) : read (k w) = w.val := funext (read_label x w)
  refine ⟨⟨k,?_⟩⟩
  intro u v e
  exact Subtype.ext ((p u).symm.trans ((congrArg read e).trans (p v)))

def decode : List Nat → Baire
| [] => fun _ => 1
| _::L => ev L

theorem read_range {W : Baire → Set Baire} {x : Baire} (t : Book W x) :
    read t∈W x ∨ ∃ L, read t=decode L := by
  obtain ⟨q,d⟩ := t
  obtain ⟨⟨f,a⟩,rfl⟩ := d
  rcases a with rfl|rfl|⟨y,w,s,rfl⟩
  · exact Or.inr ⟨[0],funext fun n => by
      change 0=ev [] n
      simp [ev]⟩
  · exact Or.inr ⟨[],rfl⟩
  by_cases l : x=y
  · subst y
    exact Or.inl (show (fun n => label x w (node x n))∈W x from
      (funext (read_label x w)).symm ▸ s)
  obtain ⟨L,b⟩ := short_label l w
  exact Or.inr ⟨0::L,b⟩

theorem upper {W : Baire → Set Baire} {x : Baire} [Infinite Q]
    (k : ↥(W x) ↪ Q) : Nonempty (Book W x ↪ Q) := by
  let u : ↥(W x) ⊕ List Nat → Baire := Sum.elim Subtype.val decode
  have p (t : Book W x) : ∃ i, read t=u i := by
    rcases read_range t with m|⟨L,a⟩
    · exact ⟨Sum.inl ⟨_,m⟩,rfl⟩
    exact ⟨Sum.inr L,a⟩
  let f (t : Book W x) := (p t).choose
  have j : Function.Injective f := by
    intro a b e
    exact read_injective ((p a).choose_spec.trans ((congrArg u e).trans (p b).choose_spec.symm))
  obtain ⟨g,s⟩ := General.split_index (infinite_iff.mpr (inferInstance : Infinite Q))
  let d : Q ⊕ Nat ↪ Q := ⟨_,Function.injective_surjInv s⟩
  let h := k.sumMap (⟨num,num_injective⟩ : List Nat ↪ Nat)
  exact ⟨((⟨f,j⟩ : _ ↪ _).trans h).trans d⟩

/-- W is arbitrary. After one choice of W fixes the semigroup and the
core, the formula holds simultaneously for every x and every infinite Q.
The map x ↦ spectrum x is independent of W. -/
theorem arbitrary_thresholds (W : Baire → Set Baire) (x : Baire) (Q : Type v) [Infinite Q] :
    spectrum x∈H Q (Core (library W)) ↔ Nonempty (↥(W x) ↪ Q) := by
  rw [index_profile (separated W)]
  obtain ⟨z,o,t,_⟩ := legal x
  refine ⟨fun p => ?_,fun k => ⟨z,o,fun _ => upper (Classical.choice k)⟩⟩
  exact ⟨(Classical.choice (contains W x)).trans (Classical.choice (p.2.2 t))⟩

def data (P : Baire → Prop) (x : Baire) : Set Baire := {_w | ¬P x}

theorem arbitrary_test (P : Baire → Prop) (x : Baire) :
    spectrum x∈H Nat (Core (library (data P))) ↔ P x := by
  rw [arbitrary_thresholds]
  constructor
  · rintro ⟨e⟩
    by_contra d
    let k : Baire ↪ ↥(data P x) := ⟨fun w => ⟨w,d⟩,fun _ _ r => congrArg Subtype.val r⟩
    exact no_nat ⟨k.trans e⟩
  intro p
  exact ⟨⟨fun _ => 0,fun a _ _ => False.elim (a.property p)⟩⟩

/-- A single countable complement with a prescribed section. Neither
the laws nor the core are assumed effective or definable. -/
theorem arbitrary_section (P : Baire → Prop) :
    ∃ (S : Type) (_ : Semigroup S) (C : Set S) (z : S),
      RepetitionZero z ∧ (∀ x y : S, x*y∈C) ∧ Nonempty ((Nat × Nat) ≃ ↥Cᶜ) ∧
      (∀ X, X∈Hstar C ↔ 0∉X ∧ 1∈X ∧ 2∉X) ∧
      ∀ x, spectrum x∈H Nat C ↔ P x := by
  let R := library (data P)
  exact ⟨Space R,inferInstance,Core R,Detector.Item.dead,(properties R).1,(properties R).2,
    outside R,fun _ => chain_profile (separated _),arbitrary_test P⟩

/-- A spectrum system viewed as a predicate on streams of truth values. -/
def system (P : Baire → Prop) (T : Nat → Prop) : Prop :=
  {h | T h}∈H Nat (Core (library (data P)))

theorem arbitrary_reduction (P : Baire → Prop) : Reduces P (system P) :=
  ⟨fun x n => n∈spectrum x,continuous,fun x => (arbitrary_test P x).symm⟩

def combine (x : Baire) :=
  if x 0=0 then diagonal (fun n => x (n+1)) else ¬diagonal (fun n => x (n+1))

def head (b : Nat) (x : Baire) : Baire
| 0 => b
| n+1 => x n

theorem head_prefix (b : Nat) : PreservesPrefixes (head b) := by
  intro n x y p i t
  cases i with
  | zero => exact rfl
  | succ i => exact p i (by omega)

theorem pull {U : (Nat → Prop) → Prop} {P : Baire → Prop}
    (s : SpectrumAnalytic U) (t : Reduces P U) : Analytic P := by
  classical
  obtain ⟨F,b,f⟩ := t
  let g : Baire → Baire := fun x n => if F x n then 1 else 0
  have e (x : Baire) : bits (g x)=F x := by
    funext n
    apply propext
    simp [bits,g]
  have j : PreservesPrefixes g := by
    intro n x y p k l
    unfold g
    rw [b k x y (p.short l.le)]
  have q : P=(fun x => U (bits (g x))) := funext fun x => propext ((f x).trans (by rw [e]))
  rw [q]
  exact Analytic.pull s j

theorem neither_analytic :
    ¬ SpectrumAnalytic (system combine) ∧
    ¬ SpectrumAnalytic (fun T => ¬ system combine T) := by
  constructor
  · intro s
    have t := (pull s (arbitrary_reduction combine)).pull (head_prefix 1)
    apply diagonal_complement
    simpa only [combine,head,Nat.one_ne_zero,ite_false] using t
  intro s
  obtain ⟨F,b,e⟩ := arbitrary_reduction combine
  have t := (pull (P:=fun x => ¬combine x) s ⟨F,b,fun x => not_congr (e x)⟩).pull (head_prefix 0)
  apply diagonal_complement
  simpa only [combine,head,ite_true] using t

#print axioms legal
#print axioms continuous
#print axioms injective
#print axioms arbitrary_thresholds
#print axioms arbitrary_section
#print axioms arbitrary_reduction
#print axioms neither_analytic
end Nathanson.CardinalBounds.Paths

/-!
## Simultaneous arbitrary reductions with a countable complement

One label tests for a letter with second coordinate zero. The other
labels pick one letter on each of the rows indexed by a path. On some
paths the test can see only second coordinates at least three. This
finite difference distinguishes the two intersection problems.
-/
namespace Nathanson.CardinalBounds.Joint
open ProductIntersections Encoding Detector Paths
open Sharp (levels)
universe v
variable {Q : Type v} {P T : Baire → Prop} {X : Set Nat}

def Thin (P : Baire → Prop) (X : Set Nat) : Prop :=
  ∀ x, ¬P x → ∃ N, ∀ n, N≤n → node x n∉levels X

def Avoid (Q : Type v) : Prop :=
  ∃ F : Q → Baire, ∀ g : Baire, ∃ q, ∀ n, F q n ≠ g n

def EventuallyAvoid (Q : Type v) : Prop :=
  ∃ F : Q → Baire, ∀ g : Baire, ∃ q, ∃ N, ∀ n, N≤n → F q n ≠ g n

theorem not_countable : ¬Avoid Nat := by
  rintro ⟨F,t⟩
  obtain ⟨q,p⟩ := t fun n => F n n
  exact p q rfl

theorem all_functions : Avoid Baire :=
  ⟨id,fun g => ⟨fun n => g n+1,fun _ => Nat.succ_ne_self _⟩⟩

theorem finite_changes [Infinite Q] : Avoid Q ↔ EventuallyAvoid Q := by
  refine ⟨fun ⟨F,t⟩ => ⟨F,fun g => ?_⟩,?_⟩
  · obtain ⟨q,e⟩ := t g
    exact ⟨q,0,fun i _ => e i⟩
  rintro ⟨F,t⟩
  obtain ⟨e⟩ := words_into (Function.Embedding.refl Q)
  let H := Infinite.natEmbedding Q
  let code (v : Q × List Nat) := e [v.1,H (num v.2)]
  have inj : Function.Injective code := by
    intro a b h
    obtain ⟨s,l⟩ := List.cons.inj (e.injective h)
    exact Prod.ext s (num_injective (H.injective (List.cons.inj l).1))
  let f := Function.invFun code
  have onto : Function.Surjective f := Function.invFun_surjective inj
  let update (p : Q × List Nat) (n : Nat) :=
    if n<p.2.length then ev p.2 n else F p.1 n
  refine ⟨update ∘ f,?_⟩
  intro g
  obtain ⟨q,N,v⟩ := t g
  let k : Baire := fun n => g n+1
  obtain ⟨j,d⟩ := onto (q,cut k N)
  refine ⟨j,?_⟩
  intro n
  simp only [Function.comp_apply,d,update,length_cut]
  split
  next a => rw [ev_cut _ a]; exact Nat.succ_ne_self _
  next => exact v n (by omega)

theorem thin_path (x : Baire) : Thin P (spectrum x) ↔ P x := by
  constructor
  · intro u
    by_contra e
    obtain ⟨k,h⟩ := u x e
    exact h k (le_refl _) (pos x k)
  intro e y t
  obtain ⟨k,d⟩ := Classical.not_forall.mp (fun h => t ((funext h : y=x).symm ▸ e))
  refine ⟨k+1,?_⟩
  intro n l m
  obtain ⟨i,p⟩ := on_path x ⟨_,m⟩
  exact d ((node_data p).2 k l)

theorem thick {P : Baire → Prop} (n : ¬Thin P X) :
    ∃ x, ¬P x ∧ ∃ e : Nat ↪ Nat, ∀ i, node x (e i)∈levels X := by
  by_contra d
  apply n
  intro x t
  let Y := {i | node x i∈levels X}
  by_contra s
  have a : Y.Infinite := by
    rw [change_iff]
    intro k
    by_contra w
    exact s ⟨k,fun i l v => w ⟨i,l,v⟩⟩
  have : Infinite Y := a.to_subtype
  let e := Infinite.natEmbedding Y
  exact d ⟨x,t,e.trans (Function.Embedding.subtype _),fun i => (e i).property⟩

inductive Probe
| zero
| path (x g : Baire)

def hit (P T : Baire → Prop) : Probe → Nat × Nat → Prop
| .zero, v => v.2=0
| .path x g, v => ∃ n, node x n=v.1 ∧ g n=v.2 ∧ (¬T x ∨ (¬P x ∧ 3≤v.2))

def tests (P T : Baire → Prop) : Rules (Nat × Nat) Probe where
  single
  | 0, j, v => hit P T j v
  | n+1, _, v => n=v.1
  pair _ _ _ _ := False
  unique _ _ _ _ h := False.elim h

abbrev Space (P T : Baire → Prop) := Item (tests P T)
abbrev Core (P T : Baire → Prop) := core (tests P T)

theorem properties (P T : Baire → Prop) :
    RepetitionZero (Item.dead : Space P T) ∧ (∀ x y : Space P T, x*y ∈ Core P T) ∧
    Nonempty ((Nat × Nat) ≃ ↥(Core P T)ᶜ) := by
  let e : Nat × Nat → ↥(Core P T)ᶜ := fun v => ⟨.raw (.atom v) [],no_atom _ _⟩
  refine ⟨repeated (fun _ _ _ _ t => False.elim t),all_products,
    ⟨Equiv.ofBijective e ⟨?_,?_⟩⟩⟩
  · intro a b t
    have g := congrArg Subtype.val t
    exact Token.atom.inj (Item.raw.inj g).1
  rintro ⟨z,d⟩
  obtain ⟨v,rfl⟩ : ∃ v, z=Item.raw (.atom v) [] := by
    by_contra m
    exact d (fun v e => m ⟨v,e⟩)
  exact ⟨v,rfl⟩

variable {A : Q → Set (Space P T)}

theorem second [Nonempty Q] (d : (⋂ q, A q)=Core P T) :
    2∈Spectrum A ↔ ∀ j, ∃ q, ∀ v∈pool (A q), ¬hit P T j v := by
  have h := failure (Classical.arbitrary Q) d 0
  constructor
  · intro p f
    by_contra t
    apply h.mpr _ p
    refine ⟨f,fun q => Or.inl ?_⟩
    by_contra u
    exact t ⟨q,fun v l e => u ⟨v,l,e⟩⟩
  intro p
  by_contra m
  obtain ⟨f,g⟩ := h.mp m
  obtain ⟨q,c⟩ := p f
  rcases g q with ⟨v,b,u⟩|⟨_,_,_,_,u⟩
  · exact c v b u
  exact u

theorem higher [Nonempty Q] (d : (⋂ q, A q)=Core P T) (n : Nat) :
    n+3∉Spectrum A ↔ ∀ q, ∃ i : Nat, (n,i)∈pool (A q) := by
  rw [failure (Classical.arbitrary Q) d (n+1)]
  constructor
  · rintro ⟨f,u⟩ q
    rcases u q with ⟨⟨k,i⟩,b,m⟩|⟨_,_,_,_,m⟩
    · change n=k at m
      exact ⟨i,m.symm ▸ b⟩
    exact False.elim m
  intro v
  refine ⟨.zero,fun q => Or.inl ?_⟩
  obtain ⟨i,b⟩ := v q
  exact ⟨(n,i),b,rfl⟩

theorem index_needed [Nonempty Q] (d : (⋂ q, A q)=Core P T)
    (t : 2∈Spectrum A) (n : ¬Thin T (Spectrum A)) : Avoid Q := by
  obtain ⟨x,u,e,m⟩ := thick n
  have h (q : Q) (k : Nat) := (higher d _).mp (m k) q
  refine ⟨fun q k => (h q k).choose,?_⟩
  intro g
  let f := Function.extend e g (fun _ => 0)
  obtain ⟨q,v⟩ := (second d).mp t (.path x f)
  refine ⟨q,fun k w => v _ (h q k).choose_spec ?_⟩
  exact ⟨e k,rfl,(e.injective.extend_apply g _ k).trans w.symm,Or.inl u⟩

variable {L : Nat → Set (Space P T)}

theorem fresh (c : (⋂ q, L q)=Core P T) (d : Chain L) (n : Nat)
    (m : n∈levels (Spectrum L)) (q : Nat) : ∃ i, (n,i)∈pool (L q) ∧ 3 ≤ i := by
  have missing (i : Nat) : ∃ j, (n,i)∉pool (L j) := by
    by_contra t
    apply no_atom (tests P T) (n,i)
    apply c.subset
    exact Set.mem_iInter.mpr fun j => Classical.byContradiction fun w => t ⟨j,w⟩
  obtain ⟨j,h⟩ := missing 0
  obtain ⟨k,g⟩ := missing 1
  obtain ⟨l,w⟩ := missing 2
  obtain ⟨i,r⟩ := (higher c n).mp m (q+j+k+l)
  have dec := (original_chain.mp ((chain_iff L).mp d)).1
  have early (a : Nat) (b : a≤q+j+k+l) : (n,i)∈pool (L a) := dec _ _ b _ r
  refine ⟨i,early _ (by omega),?_⟩
  by_contra s
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · exact h (early _ (by omega))
  · exact g (early _ (by omega))
  exact w (early _ (by omega))

theorem chain_needed (c : (⋂ q, L q)=Core P T) (d : Chain L)
    (t : 2∈Spectrum L) : Thin P (Spectrum L) := by
  by_contra n
  obtain ⟨x,u,e,m⟩ := thick n
  have h (q : Nat) := fresh c d _ (m q) q
  let g := fun q => (h q).choose
  let f := Function.extend e g (fun _ => 0)
  obtain ⟨q,v⟩ := (second c).mp t (.path x f)
  exact v _ (h q).choose_spec.1
    ⟨e q,rfl,e.injective.extend_apply g (fun _ => 0) q,Or.inr ⟨u,(h q).choose_spec.2⟩⟩

theorem intersection {U : Q → Set (Nat × Nat)}
    (m : ∀ v, ¬∀ q, v∈U q) (P T : Baire → Prop) :
    (⋂ q, enlarge (tests P T) (U q))=Core P T := by
  apply Set.Subset.antisymm
  · intro x y v t
    apply m v
    intro q
    rw [←pool_enlarge (tests P T) (U q)]
    subst x
    exact Set.mem_iInter.mp y q
  exact fun _ p => Set.mem_iInter.mpr fun _ => Or.inl p

theorem spectrum_equal (e : 2∈Spectrum A ↔ 2∈X)
    (g : ∀ n, n+3∉Spectrum A ↔ n∈levels X) (zero : 0∉X) (one : 1∈X) :
    Spectrum A=X := by
  ext h
  match h with
  | 0 => exact iff_of_false (fun t => Nat.lt_irrefl _ t.1) zero
  | 1 => exact iff_of_true ⟨by decide,rfl⟩ one
  | 2 => exact e
  | n+3 => exact not_iff_not.mp (g n)

theorem graphs [Infinite Q] (z : 0∉X) (o : 1∈X) (t : 2∈X)
    (F : Q → Baire) (d : ∀ n i, ∃ q, F q n≠i)
    (s : ∀ j, ∃ q, ∀ n∈levels X, ¬hit P T j (n,F q n)) : X∈H Q (Core P T) := by
  let U (q : Q) : Set (Nat × Nat) := {v | v.1∈levels X ∧ F q v.1=v.2}
  let B (q : Q) := enlarge (tests P T) (U q)
  have b (q : Q) : pool (B q)=U q := pool_enlarge _ _
  have c : (⋂ q, B q)=Core P T := by
    apply intersection
    intro v w
    obtain ⟨q,r⟩ := d v.1 v.2
    exact r (w q).2
  have v : Spectrum B=X := by
    apply spectrum_equal _ _ z o
    · rw [second c]
      simp only [b]
      refine iff_of_true ?_ t
      intro j
      obtain ⟨q,l⟩ := s j
      refine ⟨q,?_⟩
      rintro ⟨n,i⟩ ⟨h,r⟩
      change F q n=i at r
      subst i
      exact l n h
    intro n
    rw [higher c]
    simp only [b]
    exact ⟨fun h => (h (Classical.arbitrary Q)).choose_spec.1,fun m q => ⟨F q n,m,rfl⟩⟩
  rw [two_iff]
  apply ((data_iff B).mp ⟨c,v⟩).extend (infinite_iff.mpr inferInstance)
  obtain ⟨e⟩ := (properties P T).2.2
  let a (n : Nat) := (e (n,0)).val
  have j : Function.Injective a :=
    fun _ _ p => congrArg Prod.fst (e.injective (Subtype.ext p))
  intro L
  obtain ⟨_,⟨k,rfl⟩,w⟩ := General.infinite_range j L
  exact ⟨_,(e (k,0)).property,w⟩

theorem via_avoid [Infinite Q] (P T : Baire → Prop) (z : 0∉X) (o : 1∈X) (t : 2∈X)
    (r : Avoid Q) : X∈H Q (Core P T) := by
  obtain ⟨F,d⟩ := r
  refine graphs z o t F ?_ ?_
  · intro n i
    obtain ⟨q,c⟩ := d (fun _ => i)
    exact ⟨q,c n⟩
  intro j
  cases j with
  | zero =>
    obtain ⟨q,c⟩ := d (fun _ => 0)
    exact ⟨q,fun n _ => c n⟩
  | path x g =>
    have a : Function.Injective (node x) := fun _ _ p => (node_data p).1
    obtain ⟨q,c⟩ := d (Function.extend (node x) g (fun _ => 0))
    refine ⟨q,?_⟩
    rintro n _ ⟨k,b,u,_⟩
    change node x k=n at b
    subst n
    exact c _ (u.symm.trans (a.extend_apply g (fun _ => 0) k).symm)

theorem via_thin [Infinite Q] (P : Baire → Prop) (z : 0∉X) (o : 1∈X) (t : 2∈X)
    (b : Thin T X) : X∈H Q (Core P T) := by
  obtain ⟨e⟩ := words_into (Infinite.natEmbedding Q)
  let L := Function.invFun e
  have l : Function.Surjective L := Function.invFun_surjective e.injective
  let F (q : Q) (n : Nat) := if n∈L q then 2 else 1
  have w (q : Q) (n : Nat) : F q n=1 ∨ F q n=2 := by unfold F; split <;> simp
  refine graphs z o t F ?_ ?_
  · intro n i
    by_cases h : i=1
    · obtain ⟨q,m⟩ := l [n]
      exact ⟨q,by simp [F,m,h]⟩
    obtain ⟨q,m⟩ := l []
    exact ⟨q,by simp [F,m,Ne.symm h]⟩
  intro j
  cases j with
  | zero =>
    refine ⟨Classical.arbitrary Q,fun n _ => ?_⟩
    have := w (Classical.arbitrary Q) n
    change F _ n≠0
    omega
  | path x g =>
    have r (q : Q) (k : Nat) (u : hit P T (.path x g) (k,F q k)) : ¬T x := by
      obtain ⟨_,_,_,a⟩ := u
      exact a.resolve_right (fun p => by have := w q k; have : 3≤F q k := p.2; omega)
    by_cases u : T x
    · exact ⟨Classical.arbitrary Q,fun k _ p => r _ _ p u⟩
    obtain ⟨N,p⟩ := b x u
    obtain ⟨q,m⟩ := l (((List.range N).filter (fun i => decide (g i=1))).map (node x))
    refine ⟨q,?_⟩
    rintro k h ⟨i,t',a,_⟩
    change node x i=k at t'
    subst k
    have y : i < N := Nat.lt_of_not_ge (fun b => p i b h)
    have mem : node x i∈L q ↔ g i=1 := by
      rw [m,List.mem_map]
      constructor
      · rintro ⟨j,b,d⟩
        rw [←(node_data d).1]
        exact of_decide_eq_true (List.mem_filter.mp b).2
      intro v
      exact ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr y,decide_eq_true v⟩,rfl⟩
    change g i=F q (node x i) at a
    unfold F at a
    split at a
    next v => exact (by decide : (1:Nat)≠2) ((mem.mp v).symm.trans a)
    next v => exact v (mem.mpr a)

theorem bound (g : Baire) (N : Nat) : ∃ q, ∀ i, i < N → g i≤q := by
  induction N with
  | zero => exact ⟨0,by omega⟩
  | succ N ih =>
    obtain ⟨q,w⟩ := ih
    refine ⟨q+g N,?_⟩
    intro i t
    by_cases e : i=N
    · rw [e]; omega
    have := w i (by omega)
    omega

theorem descending (sub : ∀ x, P x → T x) (z : 0∉X) (o : 1∈X)
    (h : 2∈X → Thin P X) : X∈Hstar (Core P T) := by
  classical
  let c : Nat := if 2∈X then 1 else 0
  have small : c≤1 := by unfold c; split <;> omega
  let U (q : Nat) : Set (Nat × Nat) := {v | (v.1∈levels X ∧ q+3≤v.2) ∨
    ∃ i, q ≤ i ∧ v.1=2*i+1 ∧ v.2=c}
  let B (q : Nat) := enlarge (tests P T) (U q)
  have b (q : Nat) : pool (B q)=U q := pool_enlarge _ _
  have spare (i : Nat) : (2*i+1,c)∈U i := Or.inr ⟨i,le_refl _,rfl,rfl⟩
  have d : (⋂ q, B q)=Core P T := by
    apply intersection
    intro v m
    rcases m (v.1+v.2+1) with ⟨_,e⟩|⟨i,l,e,_⟩ <;> omega
  have r : Chain B := by
    refine ⟨?_,(change_iff _).mpr (fun i => ⟨i,le_refl _,?_⟩)⟩
    · rintro n x (s|⟨y,m,p⟩)
      · exact Or.inl s
      refine Or.inr ⟨y,?_,p⟩
      rcases m with ⟨t,u⟩|⟨i,l,e,v⟩
      · exact Or.inl ⟨t,by omega⟩
      exact Or.inr ⟨i,by omega,e,v⟩
    intro m
    have w : (2*i+1,c)∈pool (B (i+1)) := by rw [m,b]; exact spare i
    rw [b] at w
    rcases w with ⟨_,l⟩|⟨k,w,y,_⟩
    · change i+1+3≤c at l
      omega
    change 2*i+1=2*k+1 at y
    omega
  refine ⟨B,r,d,spectrum_equal ?_ ?_ z o⟩
  · rw [second d]
    simp only [b]
    constructor
    · intro p
      by_contra t
      obtain ⟨i,y⟩ := p .zero
      exact y _ (spare i) (show c=0 from ite_eq_right t)
    intro t j
    cases j with
    | zero =>
      refine ⟨0,?_⟩
      have u : c=1 := ite_eq_left t
      rintro v (⟨_,l⟩|⟨_,_,_,l⟩) (p : v.2=0) <;> omega
    | path x g =>
      by_cases p : P x
      · refine ⟨0,?_⟩
        rintro v _ ⟨_,_,_,a|a⟩
        · exact a (sub x p)
        exact a.1 p
      obtain ⟨N,l⟩ := h t x p
      obtain ⟨q,y⟩ := bound g N
      refine ⟨q,?_⟩
      rintro v m ⟨n,i,u,_⟩
      rcases m with ⟨a,w⟩|⟨k,_,e,_⟩
      · have j : n < N := Nat.lt_of_not_ge fun a' => l n a' (i.symm ▸ a)
        have := y n j
        omega
      unfold node at i
      omega
  intro n
  rw [higher d]
  simp only [b]
  constructor
  · intro p
    obtain ⟨i,⟨m,_⟩|⟨k,l,y,_⟩⟩ := p (n+1)
    · exact m
    change n=2*k+1 at y
    omega
  exact fun p q => ⟨q+3,Or.inl ⟨p,le_refl _⟩⟩

theorem chain_profile (sub : ∀ x, P x → T x) :
    X∈Hstar (Core P T) ↔ 0∉X ∧ 1∈X ∧ (2∈X → Thin P X) := by
  refine ⟨?_,fun h => descending sub h.1 h.2.1 h.2.2⟩
  rintro ⟨A,d,c,rfl⟩
  exact ⟨fun p => Nat.lt_irrefl _ p.1,⟨by decide,rfl⟩,chain_needed c d⟩

theorem index_profile [Infinite Q] (sub : ∀ x, P x → T x) :
    X∈H Q (Core P T) ↔ 0∉X ∧ 1∈X ∧ (2∈X → Thin T X ∨ Avoid Q) := by
  constructor
  · rintro ⟨A,_,c,rfl⟩
    refine ⟨fun p => Nat.lt_irrefl _ p.1,⟨by decide,rfl⟩,?_⟩
    exact fun t => or_iff_not_imp_left.mpr (index_needed c t)
  rintro ⟨z,o,b⟩
  by_cases t : 2∈X
  · rcases b t with p|p
    · exact via_thin P z o t p
    exact via_avoid P T z o t p
  obtain ⟨A,d,c,s⟩ := descending sub z o (fun h => False.elim (t h))
  have h := ((chain_iff A).mp d).2.1
  have m := Function.invFun_surjective (Infinite.natEmbedding Q).injective
  rw [two_iff]
  exact ⟨_,General.Varies.pull h _ m,((data_iff A).mp ⟨c,s⟩).pull _ m⟩

theorem joint_section (sub : ∀ x, P x → T x) (x : Baire) :
    (spectrum x∈Hstar (Core P T) ↔ P x) ∧
    (spectrum x∈H Nat (Core P T) ↔ T x) := by
  obtain ⟨z,o,t,_⟩ := legal x
  rw [chain_profile sub,index_profile sub,thin_path,thin_path]
  simp [z,o,t,not_countable]

theorem threshold (sub : ∀ x, P x → T x) (x : Baire) (Q : Type v) [Infinite Q] :
    spectrum x∈H Q (Core P T) ↔ T x ∨ EventuallyAvoid Q := by
  obtain ⟨z,o,t,_⟩ := legal x
  rw [index_profile sub,thin_path,finite_changes]
  simp [z,o,t]

#print axioms not_countable
#print axioms finite_changes
#print axioms properties
#print axioms chain_profile
#print axioms index_profile
#print axioms joint_section
#print axioms threshold
end Nathanson.CardinalBounds.Joint

namespace Nathanson.CardinalBounds.Joint
open ProductIntersections Encoding Paths

theorem simultaneously (P T : Baire → Prop) (sub : ∀ x, P x → T x) :
    ∃ (S : Type) (_ : Semigroup S) (C : Set S) (z : S),
      RepetitionZero z ∧ (∀ x y : S, x*y∈C) ∧ Nonempty ((Nat × Nat) ≃ ↥Cᶜ) ∧
      ∀ x, (spectrum x∈Hstar C ↔ P x) ∧ (spectrum x∈H Nat C ↔ T x) :=
  ⟨Space P T,inferInstance,Core P T,Detector.Item.dead,(properties P T).1,
    (properties P T).2.1,(properties P T).2.2,joint_section sub⟩

theorem two_sided (D : Set (Set Nat))
    (p : ∀ x, spectrum x∈D ↔ combine x) :
    ¬SpectrumAnalytic (fun F => {n | F n}∈D) ∧
    ¬SpectrumAnalytic (fun F => {n | F n}∉D) := by
  constructor
  · intro s
    have u := pull (P:=combine) s
      ⟨fun x n => n∈spectrum x,continuous,fun x => (p x).symm⟩
    apply diagonal_complement
    simpa only [combine,head,Nat.one_ne_zero,ite_false] using u.pull (head_prefix 1)
  intro s
  have u := pull (P:=fun x => ¬ combine x) s
    ⟨fun x n => n∈spectrum x,continuous,fun x => not_congr (p x).symm⟩
  apply diagonal_complement
  simpa only [combine,head,ite_true] using u.pull (head_prefix 0)

theorem simultaneous_nonanalytic :
    let C := Core combine combine
    H Nat C=Hstar C ∧
      ¬SpectrumAnalytic (fun F => {n | F n}∈Hstar C) ∧
      ¬SpectrumAnalytic (fun F => {n | F n}∉Hstar C) := by
  have sub : ∀ x, combine x → combine x := fun _ => id
  dsimp only
  refine ⟨?_,two_sided _ (fun x => (joint_section sub x).1)⟩
  ext X
  rw [chain_profile sub,index_profile sub]
  simp [not_countable]

#print axioms simultaneously
#print axioms simultaneous_nonanalytic
end Nathanson.CardinalBounds.Joint

/-!
## A parameter-free coanalytic-complete model

Taking both input predicates constantly false retains all branches as
tests. Failure of the order-2 condition means that the failed coordinates
hit some branch infinitely often. Even the slice with all positive even
orders successful is coanalytic-complete.
-/
namespace Nathanson.CardinalBounds.Category
open ProductIntersections Encoding Paths
open Sharp (levels)
open Joint (Thin)

def none : Baire → Prop := fun _ => False
abbrev S := Joint.Space none none
abbrev C := Joint.Core none none

theorem agreement : H Nat C = Hstar C := by
  ext X
  have idn : ∀ x, none x → none x := fun _ => id
  rw [Joint.chain_profile idn,Joint.index_profile idn]
  simp [Joint.not_countable]

def Accept (X : Nat → Prop) : Prop := {n | X n}∈Hstar C

def Reject (X : Nat → Prop) : Prop := ¬Accept X

theorem accept_iff (X : Nat → Prop) :
    Accept X ↔ ¬X 0 ∧ X 1 ∧ (X 2 → ∀ x, ∃ N, ∀ n, N ≤ n → X (node x n+3)) := by
  have idn : ∀ x, none x → none x := fun _ => id
  rw [Accept,Joint.chain_profile idn]
  simp [Thin,none,levels]

theorem rejected_iff (X : Nat → Prop) :
    Reject X ↔ X 0 ∨ ¬ X 1 ∨ (X 2 ∧ ∃ x, ∀ k, ∃ n, k≤n ∧ ¬X (node x n+3)) := by
  unfold Reject
  rw [accept_iff]
  push Not
  tauto

def ray (w : Baire) : Baire := fun n => w (2*n)
def time (w : Baire) (k : Nat) : Nat := w (2*k+1)
def run (u w : Baire) (k : Nat) :=
  k ≤ time w k ∧ ¬bits u (node (ray w) (time w k)+3)

theorem closed_run : ClosedPair (fun u w => bits u 2 ∧ ∀ k, run u w k) := by
  intro u w h
  by_cases b : bits u 2
  · obtain ⟨k,d⟩ := Classical.not_forall.mp (fun a => h ⟨b,a⟩)
    let n := time w k
    let r := node (ray w) n
    refine ⟨2*k+2*n+r+5,?_⟩
    intro v z f g a
    have l : time z k=n := (g (2*k+1) (by omega)).symm
    have j : node (ray z) n=r := by
      have e : Agree n (ray w) (ray z) := fun i t => g (2*i) (by omega)
      unfold r node
      rw [cut_congr e]
    have t := a.2 k
    rw [run,l,j] at t
    apply d
    refine ⟨t.1,fun p => t.2 ?_⟩
    change v (r+3)≠0
    rw [←f _ (by omega)]
    exact p
  refine ⟨3,?_⟩
  intro v z f _ a
  exact b (show u 2 ≠ 0 from by rw [f 2 (by omega)]; exact a.1)

theorem analytic_run :
    Analytic (fun u => bits u 2 ∧ ∃ x, ∀ k, ∃ n, k≤n ∧ ¬bits u (node x n+3)) := by
  refine ⟨_,closed_run,fun u => ?_⟩
  constructor
  · rintro ⟨b,x,h⟩
    let f (k : Nat) := (h k).choose
    let w (i : Nat) := if i%2=0 then x (i/2) else f (i/2)
    have e : ray w=x := by
      funext n
      rw [ray,show w (2*n)=x (2*n/2) from ite_eq_left (by omega),show 2*n/2=n by omega]
    have t (k : Nat) : time w k=f k := by
      rw [time,show w (2*k+1)=f ((2*k+1)/2) from ite_eq_right (by omega),
        show (2*k+1)/2=k by omega]
    refine ⟨w,b,?_⟩
    intro k
    rw [run,t,e]
    exact (h k).choose_spec
  rintro ⟨w,b,h⟩
  exact ⟨b,ray w,fun k => ⟨_,h k⟩⟩

theorem upper : SpectrumAnalytic Reject := by
  let P : Nat → Baire → Prop
  | 0 => fun u => bits u 0
  | 1 => fun u => ¬ bits u 1
  | _+2 => fun u => bits u 2 ∧ ∃ x, ∀ k, ∃ n, k≤n ∧ ¬bits u (node x n+3)
  have h (n : Nat) : Analytic (P n) := by
    match n with
    | 0 => exact .basic 1 (fun _ _ a => by simp only [P,bits,a 0 (by omega)])
    | 1 => exact .basic 2 (fun _ _ a => by simp only [P,bits,a 1 (by omega)])
    | _+2 => exact analytic_run
  apply (Analytic.union h).congr
  intro x
  rw [rejected_iff]
  constructor
  · rintro ⟨n,d⟩
    match n with
    | 0 => exact Or.inl d
    | 1 => exact Or.inr (Or.inl d)
    | _+2 => exact Or.inr (Or.inr d)
  rintro (p|p|p)
  · exact ⟨0,p⟩
  · exact ⟨1,p⟩
  exact ⟨2,p⟩

def marked (T : List Nat → List Nat → Prop) (x : Baire) (v : List Nat) :=
  ∀ k, k≤v.length → T (cut x k) (cut (ev v) k)

def orders (T : List Nat → List Nat → Prop) (x : Baire) (h : Nat) :=
  0<h ∧ ¬∃ v, h=2*num v+3 ∧ marked T x v

theorem legal_orders (T : List Nat → List Nat → Prop) (x : Baire) :
    ¬orders T x 0 ∧ orders T x 1 ∧ orders T x 2 ∧ ∀ k, orders T x (2*k+2) := by
  refine ⟨fun p => Nat.lt_irrefl _ p.1,⟨by omega,?_⟩,⟨by omega,?_⟩,fun k => ⟨by omega,?_⟩⟩ <;>
    rintro ⟨_,e,_⟩ <;> omega

theorem order_cont (T : List Nat → List Nat → Prop) (h : Nat) (x y : Baire)
    (a : Agree h x y) : orders T x h ↔ orders T y h := by
  have p (v w : Baire) (l : Agree h v w) (q : orders T v h) : orders T w h := by
    refine ⟨q.1,?_⟩
    rintro ⟨s,t,d⟩
    apply q.2
    refine ⟨s,t,?_⟩
    intro k r
    have m := num_bound s
    rw [cut_congr (l.short (show k≤h by omega))]
    exact d _ r
  exact ⟨p x y a,p y x (fun i t => (a i t).symm)⟩

theorem eq_cut {k n : Nat} (h : k≤n) (y : Baire) : cut (ev (cut y n)) k=cut y k :=
  cut_congr (fun i t => ev_cut y (by omega))

theorem rejection (T : List Nat → List Nat → Prop) (x : Baire) :
    Reject (orders T x) ↔ ∃ y : Baire, ∀ k, T (cut x k) (cut y k) := by
  obtain ⟨z,o,t,_⟩ := legal_orders T x
  rw [rejected_iff]
  constructor
  · rintro (a|a|⟨_,y,d⟩)
    · exact False.elim (z a)
    · exact False.elim (a o)
    refine ⟨y,?_⟩
    intro k
    obtain ⟨n,l,h⟩ := d k
    have e : ∃ v, node y n+3=2*num v+3 ∧ marked T x v :=
      Classical.byContradiction fun g => h ⟨by omega,g⟩
    obtain ⟨v,a,p⟩ := e
    unfold node at a
    obtain rfl := num_injective (show num v=num (cut y n) by omega)
    have m := p k (by simpa only [length_cut] using l)
    rw [eq_cut l] at m
    exact m
  rintro ⟨y,a⟩
  refine Or.inr (Or.inr ⟨t,y,?_⟩)
  intro k
  refine ⟨k,le_refl _,fun p => p.2 ⟨cut y k,rfl,?_⟩⟩
  intro i h
  rw [length_cut] at h
  rw [eq_cut h]
  exact a i

theorem hard : Hard Reject := by
  intro P h
  obtain ⟨T,w⟩ := analytic_iff_prefix.mp h
  exact ⟨orders T,order_cont T,fun x => (w x).trans (rejection T x).symm⟩

#print axioms agreement
#print axioms upper
#print axioms hard
end Nathanson.CardinalBounds.Category

namespace Nathanson.CardinalBounds.Category
open ProductIntersections Encoding MeasureTheory

def PositiveEven (X : Nat → Prop) := ∀ k, X (2*k+2)

theorem even_upper : SpectrumAnalytic (fun X => ¬(Accept X ∧ PositiveEven X)) := by
  let P : Nat → Baire → Prop
  | 0 => fun u => Reject (bits u)
  | k+1 => fun u => ¬bits u (2*k+2)
  have h (n : Nat) : ProductIntersections.Encoding.Analytic (P n) := by
    match n with
    | 0 => exact upper
    | k+1 =>
      exact .basic (2*k+3) (fun _ _ a => by simp only [P,bits,a (2*k+2) (by omega)])
  apply (ProductIntersections.Encoding.Analytic.union h).congr
  intro x
  constructor
  · rintro ⟨n,d⟩ ⟨g,m⟩
    cases n with
    | zero => exact d g
    | succ i => exact d (m i)
  intro t
  by_cases p : Accept (bits x)
  · obtain ⟨k,w⟩ := Classical.not_forall.mp (fun w => t ⟨p,w⟩ : ¬ PositiveEven (bits x))
    exact ⟨k+1,w⟩
  exact ⟨0,p⟩

theorem even_hard : Hard (fun X => ¬(Accept X ∧ PositiveEven X)) := by
  intro P h
  obtain ⟨T,w⟩ := analytic_iff_prefix.mp h
  refine ⟨orders T,order_cont T,fun x => ?_⟩
  rw [w x,←rejection]
  have e : PositiveEven (orders T x) := (legal_orders T x).2.2.2
  exact ⟨fun g p => g p.1,fun t p => t ⟨p,e⟩⟩

def CoComplete (D : Set Cantor) :=
  AnalyticSet Dᶜ ∧ ¬AnalyticSet D ∧ ¬MeasurableSet D ∧
    ∀ A : Set Sequences, AnalyticSet Aᶜ →
      ∃ f : Sequences → Cantor, Continuous f ∧ A=f ⁻¹' D

theorem coanalytic {U : (Nat → Prop) → Prop}
    (p : SpectrumAnalytic (fun F => ¬U F)) (q : Hard (fun F => ¬U F)) :
    CoComplete (asCantor U) := by
  have e : asCantor (fun X => ¬U X)=(asCantor U)ᶜ := rfl
  refine ⟨e ▸ (cantor_equivalence _).mp p,?_,?_,?_⟩
  · intro c
    have h := (cantor_equivalence U).mpr c
    exact q.complement (by simpa only [not_not] using h)
  · intro m
    exact nonmeasurable q (e.symm ▸ m.compl)
  intro A a
  obtain ⟨f,t,d⟩ := hard_standard q Aᶜ a
  rw [e,Set.preimage_compl] at d
  exact ⟨f,t,compl_injective d⟩

theorem coanalytic_complete :
    H Nat C=Hstar C ∧
    CoComplete {u : Cantor | {n | u n=true}∈Hstar C} ∧
    CoComplete {u : Cantor | {n | u n=true}∈Hstar C ∧ ∀ k, u (2*k+2)=true} :=
  ⟨agreement,coanalytic (U:=Accept) upper hard,
    coanalytic (U:=fun F => Accept F ∧ PositiveEven F) even_upper even_hard⟩

theorem jump (Q : Type*) [Infinite Q] (p : Joint.EventuallyAvoid Q) (X : Set Nat) :
    X∈H Q C ↔ 0∉X ∧ 1∈X := by
  have idn : ∀ x, none x → none x := fun _ => id
  rw [Joint.index_profile idn,Joint.finite_changes]
  simp [p]

#print axioms even_upper
#print axioms even_hard
#print axioms coanalytic_complete
#print axioms jump
end Nathanson.CardinalBounds.Category

namespace Nathanson.CardinalBounds.Category
open ProductIntersections Encoding MeasureTheory

theorem small_indices (Q : Type*) [Infinite Q] (p : ¬Joint.EventuallyAvoid Q) :
    H Q C = Hstar C := by
  have idn : ∀ x, none x → none x := fun _ => id
  ext X
  rw [Joint.index_profile idn,Joint.chain_profile idn,Joint.finite_changes]
  simp [p]

theorem exact_threshold (Q : Type*) [Infinite Q] :
    (∀ X, X∈H Q C ↔ 0∉X ∧ 1∈X) ↔ Joint.EventuallyAvoid Q := by
  refine ⟨?_,jump Q⟩
  intro u
  let x : Baire := fun _ => 0
  have r := Paths.legal x
  have g := (u _).mpr ⟨r.1,r.2.1⟩
  exact ((Joint.threshold (P:=none) (T:=none) (fun _ => id) x Q).mp g).resolve_left id

theorem arbitrary_standard :
    ∃ f : Sequences → Cantor, Continuous f ∧ Function.Injective f ∧
      (∀ x k, f x (2*k+2)=true) ∧
      ∀ P T : Set Sequences, P ⊆ T →
        ∃ (G : Type) (_ : Semigroup G) (D : Set G) (z : G),
          RepetitionZero z ∧ (∀ x y : G, x*y∈D) ∧ Nonempty ((Nat × Nat) ≃ ↥Dᶜ) ∧
          P = f ⁻¹' {u | {n | u n=true}∈Hstar D} ∧
          T = f ⁻¹' {u | {n | u n=true}∈H Nat D} := by
  let U := fun x n => n∈Paths.spectrum x
  obtain ⟨f,t,h⟩ := continuous_decision (F:=U) Paths.continuous
  have g (x : Baire) : {n | f x n=true}=Paths.spectrum x := by
    ext n
    exact Iff.of_eq (congrFun (h x) n)
  refine ⟨f,t,?_,?_,?_⟩
  · intro x y d
    apply Paths.injective
    rw [←g x,←g y,d]
  · intro x k
    have a := (Paths.legal x).2.2.2 (k+1) (by omega)
    rw [show 2*(k+1)=2*k+2 by omega] at a
    exact (g x).symm.subset a
  intro P T a
  obtain ⟨G,m,D,z,r,u,c,b⟩ := Joint.simultaneously (fun x => x∈P) (fun x => x∈T)
    (fun _ h => a h)
  refine ⟨G,m,D,z,r,u,c,Set.ext fun x => ?_,Set.ext fun x => ?_⟩
  · change x∈P ↔ {n | f x n=true}∈Hstar D
    rw [g x]
    exact (b x).1.symm
  change x∈T ↔ {n | f x n=true}∈H Nat D
  rw [g x]
  exact (b x).2.symm

#print axioms small_indices
#print axioms exact_threshold
#print axioms arbitrary_standard
end Nathanson.CardinalBounds.Category
