import IntegerPatterns

/-!
Complete classification on one prescribed infinite subset of ℤ for
Nathanson's two original notions of family. The arbitrary indexed
family of Problem 2 can always be replaced by a strict chain here.
-/
set_option autoImplicit false
namespace IntegerEncoding
open SumIntersections
open ProductIntersections (Word SemigroupOn)
open ProductIntersections.Encoding (Tag)
universe v

def addition : SemigroupOn Int := ⟨(·+·),Int.add_assoc⟩

variable {Q : Type v} {A : Q → Family} {X : Nat → Prop} {h k : Nat} {x : Int}

theorem foldl_int (L : List Int) (y : Int) : L.foldl addition.op y = y+L.sum := by
  induction L generalizing y with
  | nil => simp
  | cons a L ih =>
    rw [List.foldl_cons,ih,List.sum_cons,←Int.add_assoc]
    rfl

theorem word_fold (C : Family) (p : 0<h) : Word addition.op C h x ↔ Fold C h x := by
  constructor
  · rintro ⟨L,t,⟨a,R,rfl,e⟩,w⟩
    exact ⟨a::R,t,w,by rw [List.sum_cons]; rwa [foldl_int] at e⟩
  · rintro ⟨L,t,w,e⟩
    cases L with
    | nil => simp at t; omega
    | cons a R =>
      exact ⟨_,t,⟨a,R,rfl,by rw [foldl_int]; rwa [List.sum_cons] at e⟩,w⟩

def Common (A : Q → Family) (h : Nat) (x : Int) := ∀ q, Fold (A q) h x

structure Data (A : Q → Family) (X : Nat → Prop) : Prop where
  inside : ∀ z, core z → Common A 1 z
  spec : ∀ h, 0<h → (X h ↔ ∀ z, Common A h z ↔ Fold core h z)

theorem Data.lower (p : Data A X) (i : h ≤ k) (s : X k) (t : 0<h) (r : Common A h x) :
    Mix core marks h x := by
  suffices ∀ d h x, k=h+d → 0<h → Common A h x → Mix core marks h x from
    this (k-h) h x (by omega) t r
  intro d
  induction d with
  | zero =>
    intro m y e pos w
    rw [show m=k by omega] at w ⊢
    exact ⟨_,Expr.nil _ (((p.spec k (by omega)).mp s y).mp w)⟩
  | succ d ih =>
    intro m y e pos w
    apply read_probe
    intro c b
    exact ih (m+1) (y+c) (by omega) (by omega) (fun q => (w q).add (p.inside c b q))

def active (A : Q → Family) (t : Tag) :=
  ∃ a, marks a ∧ a.tag=t ∧ Common A (cost a) a.val

theorem Data.extract (p : Data A X) : Pattern X (active A) := by
  constructor
  · rintro t ⟨a,d,rfl,v⟩ s
    exact global_rigidity.hole d (((p.spec _ (Nat.lt_of_lt_of_le (by decide) (weight_ge _))).mp s _).mp v)
  · rintro t u ⟨a,d,rfl,v⟩ ⟨b,e,rfl,w⟩ bad s
    have l := weight_ge a.tag
    exact global_rigidity.pair_hole d e bad
      (((p.spec (weight a.tag+weight b.tag) (by omega)).mp s _).mp fun q => (v q).add (w q))
  · rintro h pos bad ⟨k,l,g⟩
    have extra : ∃ x, Common A h x ∧ ¬ Fold core h x := by
      apply Classical.byContradiction
      intro no
      apply bad
      apply (p.spec h pos).mpr
      intro x
      exact ⟨fun v => Classical.byContradiction fun w => no ⟨x,v,w⟩,
        fun f q => f.mono fun z u => Fold.one.mp (p.inside z u q)⟩
    obtain ⟨x,w,r⟩ := extra
    rcases ordinary_or_defect (p.lower l g pos w) with t|⟨a,d,rfl,rfl⟩|⟨a,b,_,_,f,z,_⟩
    · exact False.elim (r t)
    · exact .inl ⟨a.tag,⟨a,d,rfl,w⟩,rfl⟩
    · exact .inr ⟨a.tag,b.tag,f,z⟩

theorem of_realization
    (r : ProductIntersections.General.Realizes addition.op core X A) : Good X := by
  obtain ⟨z,o⟩ := ProductIntersections.GraphCode.sanity r
  have p : Data A X := by
    constructor
    · exact fun x f q => Fold.one.mpr ((r.core x).mp f q)
    · intro h pos
      rw [r.orders]
      constructor
      · rintro ⟨_,t⟩ x
        have u := t x
        simp only [word_fold _ pos] at u
        exact u.symm
      · intro f
        refine ⟨pos,fun x => ?_⟩
        simp only [word_fold _ pos]
        exact (f x).symm
  exact ⟨z,o,_,p.extract⟩

theorem realize_strict (g : Good X) :
    ∃ A, Strict A ∧ ProductIntersections.General.Realizes addition.op core X A := by
  obtain ⟨A,d,c,w⟩ := g.build
  refine ⟨A,d,fun x => (c x).symm,fun h => ?_⟩
  rw [w h]
  constructor
  · rintro ⟨pos,e⟩
    refine ⟨pos,fun z => ?_⟩
    simp only [word_fold _ pos]
    exact (e z).symm
  · rintro ⟨pos,f⟩
    refine ⟨pos,fun z => ?_⟩
    have v := f z
    simp only [word_fold _ pos] at v
    exact v.symm

theorem chain_of_strict {B : Nat → Family} (d : Strict B) :
    ProductIntersections.OriginalChain B :=
  ProductIntersections.original_chain.mpr
    ⟨fun _ _ e => Decreasing.later (fun n => (d n).1) e,fun i => ⟨i,Nat.le_refl _,(d i).2⟩⟩

theorem integers_six : ProductIntersections.InFamily addition core X ↔ Good X := by
  constructor
  · rintro ⟨B,_,c,r⟩
    exact of_realization (A:=B) ⟨fun z => (c z).symm,r⟩
  · intro g
    obtain ⟨B,d,r⟩ := realize_strict g
    exact ⟨B,chain_of_strict d,fun z => (r.core z).symm,r.orders⟩

theorem integers_two (q : ProductIntersections.General.InfiniteType Q) :
    ProductIntersections.General.InFamily Q addition core X ↔ Good X := by
  constructor
  · rintro ⟨_,_,r⟩
    exact of_realization r
  · intro g
    obtain ⟨B,d,r⟩ := realize_strict g
    have v : ProductIntersections.General.Varies B := (chain_of_strict d).2.1
    obtain ⟨f,s⟩ := ProductIntersections.General.split_index q
    let u : Q → Nat := fun t => Sum.elim (fun _ => 0) id (f t)
    have full : Function.Surjective u := by
      intro i
      obtain ⟨t,e⟩ := s (.inr i)
      exact ⟨t,by simp [u,e]⟩
    exact ⟨_,v.pull u full,r.pull u full⟩

#print axioms word_fold
#print axioms integers_two
#print axioms integers_six
end IntegerEncoding
