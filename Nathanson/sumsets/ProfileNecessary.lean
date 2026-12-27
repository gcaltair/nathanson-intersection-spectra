import Profiles

/-!
# Necessary conditions on a whole family of spectra

A countable semigroup has a countable collection of finite lists of
prescribed products. For each list we test *all* supersets of the core
that realize those products. Adding requests can only shrink the set
of successful orders. Lists cut out of one realization still admit that
whole realization and so preserve the core and infinite variation.
-/
set_option autoImplicit false
namespace Nathanson.Profiles
open ProductIntersections
universe u v

section
variable {S : Type u} [Semigroup S]

private abbrev represented (B : Set S) := Word (law S).op (fun z => z ∈ B)

private def score (C : Set S) (D : Set (Set S)) : Set Nat :=
  {h | 0 < h ∧ ∀ x, (∀ B ∈ D, represented B h x) → represented C h x}

private def allowed (C : Set S) (L : Finset (Nat × S)) : Set (Set S) :=
  {B | C ⊆ B ∧ ∀ p ∈ L, represented B p.1 p.2}

private theorem score_mono {C : Set S} {D E : Set (Set S)} (s : D ⊆ E) :
    score C D ⊆ score C E :=
  fun _ t => ⟨t.1,fun x w => t.2 x fun B b => w B (s b)⟩

variable [Countable S] {C : Set S} {D : Set (Set S)}

/-- Reindex even an uncountable class of admissible sets by the given Q. -/
private theorem score_mem (Q : Type v) [Infinite Q] (e : D.Infinite)
    (inside : ∀ B ∈ D, C ⊆ B) (avoid : ∀ z ∉ C, ∃ B ∈ D, z ∉ B) :
    score C D ∈ H Q C := by
  let _ : Infinite D := e.to_subtype
  obtain ⟨_,j⟩ := Countable.exists_injective_nat S
  rw [two_iff,General.countable_core (R:=↥D) (infinite_iff.mpr inferInstance)
    (infinite_iff.mpr inferInstance) (Encoding.countable_covered j _)]
  let A : D → Set S := Subtype.val
  refine ⟨_,(range_iff A).mpr (Set.infinite_range_of_injective Subtype.val_injective),
    fun z => ⟨fun t q => inside _ q.property t,?_⟩,fun h => ?_⟩
  · intro t
    by_contra n
    obtain ⟨B,b,f⟩ := avoid z n
    exact f (t ⟨B,b⟩)
  · constructor
    · intro p
      refine ⟨p.1,fun x => ⟨fun w q => w.mono fun _ b => inside _ q.property b,?_⟩⟩
      exact fun w => p.2 x fun B b => w ⟨B,b⟩
    · intro p
      exact ⟨p.1,fun x w => (p.2 x).mpr fun q => w _ q.property⟩

/-- The co-singletons give the lower bound simultaneously for all orders. -/
private theorem least_two (Q : Type v) [Infinite Q] (inf : (Set.univ \ C).Infinite) :
    ∃ M, Base (H Q C) M := by
  let T := Set.univ \ C
  let _ : Infinite T := inf.to_subtype
  let omitOne : T → Set S := fun z => {y | y ≠ z.val}
  have inj : Function.Injective omitOne := by
    intro a b e
    apply Subtype.ext
    by_contra n
    have t : a.val ∈ omitOne b := n
    rw [← e] at t
    exact t rfl
  refine ⟨score C (Set.range omitOne),indexed_analytic Q C,
    score_mem Q (Set.infinite_range_of_injective inj) ?_ ?_,?_,?_⟩
  · rintro _ ⟨z,rfl⟩ x p e
    exact z.property.2 (e ▸ p)
  · intro z p
    let i : T := ⟨z,Set.mem_univ z,p⟩
    exact ⟨_,Set.mem_range_self i,fun n => n rfl⟩
  · intro X u h t
    obtain ⟨A,_,r⟩ := two_iff.mp u
    apply (r.orders h).mpr
    refine ⟨t.1,fun x => ⟨fun w q => w.mono fun z b => (r.core z).mp b q,?_⟩⟩
    intro w
    apply t.2 x
    rintro _ ⟨z,rfl⟩
    have v : ∃ q, ¬ A q z.val := by
      by_contra n
      exact z.property.2 ((r.core _).mpr fun q => Classical.byContradiction fun b => n ⟨q,b⟩)
    obtain ⟨q,f⟩ := v
    exact (w q).mono fun _ b e => f (e ▸ b)
  · intro X u
    exact (Nathanson.problem_two.mp u).2.imp_right And.left

variable {Q : Type v} [Infinite Q] {X : Set Nat} {A : Q → Set S}

private theorem enlarge (v : (Set.range A).Infinite)
    (r : General.Realizes (law S).op (fun z => z ∈ C) (fun h => h ∈ X)
      (fun q z => z ∈ A q))
    (inside : ∀ B ∈ D, C ⊆ B) (keep : ∀ q, A q ∈ D) :
    score C D ∈ H Q C ∧ X ⊆ score C D := by
  have e : D.Infinite := v.mono (by rintro _ ⟨q,rfl⟩; exact keep q)
  refine ⟨score_mem Q e inside ?_,?_⟩
  · intro z n
    by_contra f
    exact n ((r.core z).mpr fun q => Classical.byContradiction fun b => f ⟨_,keep q,b⟩)
  · intro h t
    have s := (r.orders h).mp t
    exact ⟨s.1,fun x w => (s.2 x).mpr fun q => w _ (keep q)⟩

private theorem internal_two (Q : Type v) [Infinite Q] (C : Set S)
    (nonempty : (H Q C).Nonempty) : Internal (H Q C) := by
  classical
  obtain ⟨Y,y⟩ := nonempty
  obtain ⟨x₀,_⟩ := (Nathanson.problem_two.mp y).1.nonempty
  have top : AllPos ∈ H Q C := by
    obtain ⟨A,v,a⟩ := y
    have s := (enlarge (D:={B | C ⊆ B}) v ((data_iff A).mp a)
      (fun _ t => t) (fun q z b => (((data_iff A).mp a).core z).mp b q)).1
    have eq : score C {B | C ⊆ B} = AllPos :=
      Set.Subset.antisymm (fun _ p => p.1) fun _ p => ⟨p,fun _ w => w C Set.Subset.rfl⟩
    exact eq ▸ s
  let YL (L : Finset (Nat × S)) := score C (allowed C L)
  obtain ⟨codeL,inj⟩ := Countable.exists_injective_nat (Finset (Nat × S))
  let B (n : Nat) :=
    let Z := YL (Function.invFun codeL n)
    if Z ∈ H Q C then Z else AllPos
  refine ⟨top,B,?_,?_⟩
  · intro n
    dsimp only [B]
    split
    · assumption
    · exact top
  · rintro X ⟨A,v,a⟩
    have r := (data_iff A).mp a
    let bad := Omitted (fun h => h ∈ X)
    obtain ⟨w,hw⟩ := labels (fun h => h ∈ X) x₀
      (fun h x => ¬ represented C h x ∧ ∀ q, represented (A q) h x)
      (fun _ b => r.bad b)
    let L (n : Nat) := ((Finset.range n).filter bad).image (fun i => (i,w i))
    have good (n : Nat) : YL (L n) ∈ H Q C ∧ X ⊆ YL (L n) := by
      refine enlarge (D:=allowed C (L n)) v r (fun _ t => t.1)
        (fun q => ⟨fun z t => (r.core z).mp t q,?_⟩)
      intro p u
      obtain ⟨i,e,rfl⟩ := Finset.mem_image.mp u
      exact (hw i (Finset.mem_filter.mp e).2).2 q
    have eq (n : Nat) : B (codeL (L n)) = YL (L n) := by
      dsimp only [B]
      rw [Function.leftInverse_invFun inj,ite_eq_left (good n).1]
    refine ⟨fun n => codeL (L n),?_,?_,?_⟩
    · intro i j le
      rw [eq,eq]
      have s : L i ⊆ L j :=
        Finset.image_mono _ (Finset.filter_subset_filter _ (Finset.range_mono le))
      exact score_mono fun _ t => ⟨t.1,fun p u => t.2 p (s u)⟩
    · intro n
      rw [eq]
      exact (good n).2
    · intro n h lt t
      rw [eq] at t
      by_contra no
      have b : bad h := ⟨t.1,no⟩
      have p : (h,w h) ∈ L n :=
        Finset.mem_image.mpr ⟨h,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,b⟩,rfl⟩
      exact (hw h b).1 (t.2 (w h) fun _ u => u.2 _ p)

end

theorem needed_two {S : Type u} [Semigroup S] [Countable S] (Q : Type v) [Infinite Q]
    (C : Set S) (r : (H Q C).Nonempty) : (∃ M, Base (H Q C) M) ∧ Internal (H Q C) := by
  exact ⟨least_two Q (Nathanson.problem_two.mp r.choose_spec).1,internal_two Q C r⟩

theorem needed_six {S : Type u} [Semigroup S] [Countable S]
    (C : Set S) (r : (Hstar C).Nonempty) : ∃ M, Base (Hstar C) M := by
  obtain ⟨Y,y⟩ := r
  let c : Family S := fun z => z ∈ C
  let d : Family S := fun z => z ∉ C
  have inf : Unbounded d := nonempty_family.mp
    ⟨_,(in_family_iff.mp (six_iff.mp y)).2⟩
  let M := {h | 0 < h ∧ Good (law S).op c d h}
  refine ⟨M,chain_analytic C,?_,?_,?_⟩
  · apply six_iff.mpr
    apply in_family_iff.mpr
    exact ⟨fun p => Nat.lt_irrefl _ p.1,
      classification.mpr ⟨d,fun _ t => t,inf,fun _ p => ⟨And.right,fun t => ⟨p,t⟩⟩⟩⟩
  · intro X u h p
    obtain ⟨_,o,_,m⟩ := classification.mp (in_family_iff.mp (six_iff.mp u)).2
    exact (m h p.1).mpr (p.2.thin o)
  · intro X u
    obtain ⟨n,t⟩ := in_family_iff.mp (six_iff.mp u)
    obtain ⟨_,_,_,m⟩ := classification.mp t
    exact ⟨n,(m 1 Nat.zero_lt_one).mpr (Good.one _ _ _)⟩

#print axioms needed_two
#print axioms needed_six
end Nathanson.Profiles
