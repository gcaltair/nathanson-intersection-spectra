import PrescribedCore
import Mathlib.Order.Preorder.Finite

/-!
# Compressing arbitrary families into finitely many strict chains

For a fixed nonempty finite core in an infinite abelian group, the
arbitrary families of Nathanson's Problem 2 can be replaced by a union
of finitely many strictly decreasing sequences as in Problem 6. The
number of sequences admits a uniform bound via the minimal scalar images
of the original family.

All sequences use the same core; for every unsuccessful order, the same
extraneous sum occurs in every term of all the sequences.
-/

set_option autoImplicit false
namespace AbelianSpectra
namespace Compression
universe u v w

section
variable {G : Type u} [AddCommGroup G] {C : Set G} {X : Nat → Prop} {Q : Type v}
  {A : Q → Set G} {D : Set G} {w : Nat → G} {h k e : Nat} {x a : G}

def Image (e : Nat) (B : Set G) : Set G := (fun x => e • x) '' B

theorem image_subset (B : Set G) (e : Nat) : Image e B ⊆ multiples G e :=
  fun _ ⟨a,_,eq⟩ => ⟨a,eq⟩

theorem image_mono (e : Nat) {U V : Set G} (s : U ⊆ V) : Image e U ⊆ Image e V :=
  fun _ ⟨a,p,eq⟩ => ⟨a,s p,eq⟩

def PersistOver (A : Q → Set G) (e : Nat) (D : Set G) (h : Nat) : Set G :=
  {x | ∀ q, D ⊆ Image e (A q) → x ∈ Sums (A q) h}

/-- This auxiliary alphabet is finite at each order even for uncountable G and Q. -/
def Symbols (C : Set G) (e : Nat) (w : Nat → G) (h : Nat) :=
  C ∪ multiples G e ∪ (w '' upto h)

theorem symbols_mono (C : Set G) (e : Nat) (w : Nat → G) (le : h ≤ k) :
    Symbols C e w h ⊆ Symbols C e w k := by
  rintro _ (q | ⟨i,hi,rfl⟩)
  · exact .inl q
  · exact .inr ⟨i,Nat.le_trans hi le,rfl⟩

/-- Intersect the persistence condition with a finite alphabet bound.
Insist on exactly C in row 1 even when a subfamily has larger intersection. -/
def Rows (C : Set G) (A : Q → Set G) (e : Nat) (D : Set G) (w : Nat → G) (h : Nat) :=
  {x | x ∈ Sums (Symbols C e w h) h ∧ x ∈ PersistOver A e D h ∧ (h=1 → x ∈ C)}

theorem first (inc : ∀ q, C ⊆ A q) : Rows C A e D w 1 = C := by
  apply Set.ext
  intro x
  refine ⟨fun a => a.2.2 rfl,fun t => ?_⟩
  exact ⟨sum_one.mpr (.inl (.inl t)),fun q _ => sum_one.mpr (inc q t),fun _ => t⟩

theorem rows_table (f : C.Finite) (z : 0 ∈ C) (m : Modulus G e)
    (inc : ∀ q, C ⊆ A q) (D : Set G) (w : Nat → G) : Table (Rows C A e D w) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    have s : (Symbols C e w h).Finite := (f.union m.finite).union ((upto_fin h).image w)
    exact (sums_finite s h).subset (fun _ p => p.1)
  · intro x
    refine ⟨fun p => sum_zero.mp p.1,?_⟩
    rintro rfl
    exact ⟨sums_zero _,fun _ _ => sums_zero _,by omega⟩
  · rwa [first inc]
  · intro i j a b p r
    refine ⟨sum_add (sum_mono p.1 (symbols_mono _ _ _ (by omega)))
      (sum_mono r.1 (symbols_mono _ _ _ (by omega))),
      fun q d => sum_add (p.2.1 q d) (r.2.1 q d),?_⟩
    intro eq
    by_cases iz : i=0
    · subst i
      rw [sum_zero.mp p.1,zero_add]
      exact r.2.2 (by omega)
    · have jz : j=0 := by omega
      subst j
      rw [sum_zero.mp r.1,add_zero]
      exact p.2.2 (by omega)

theorem image_row [Infinite G] (z : 0 ∈ C) (m : Modulus G e)
    (q : Q) : Image e (A q) ⊆ Rows C A e (Image e (A q)) w e := by
  intro x t
  have ne : e ≠ 1 := by
    intro one
    subst e
    apply Set.infinite_univ (α:=G)
    exact m.finite.subset fun a _ => ⟨a,one_nsmul a⟩
  refine ⟨?_,?_,fun one => False.elim (ne one)⟩
  · by_cases p : e=0
    · obtain ⟨a,_,rfl⟩ := t
      rw [p]
      exact sum_zero.mpr (zero_nsmul _)
    · exact pad_zero (.inl (.inl z))
        (sum_one.mpr (.inl (.inr (image_subset _ _ t)))) (by omega)
  · intro r d
    obtain ⟨b,u,rfl⟩ := d t
    exact sum_repeat e u

/-- Keep chosen sums simultaneously while admitting no extraneous
persistent sum absent in a member with larger scalar image. -/
theorem shrink [Infinite G] (f : C.Finite) (z : 0 ∈ C) (m : Modulus G e)
    (inc : ∀ q, C ⊆ A q) (targets : ∀ h, 2 ≤ h → ∀ q, w h ∈ Sums (A q) h)
    (q : Q) :
    ∃ L : Nat → Set G, Strict L ∧ (∀ x, x ∈ C ↔ ∀ n, x ∈ L n) ∧
      (∀ h, 2 ≤ h → w h ∈ Persistent L h) ∧
      (∀ h, Persistent L h ⊆ PersistOver A e (Image e (A q)) h) := by
  classical
  let D := Image e (A q)
  let T := Rows C A e D w
  let w' := fun h => if 2 ≤ h then w h else 0
  have t : Table T := rows_table f z m inc D w
  have one : T 1 = C := first inc
  have s : ∀ h, w' h ∈ T h ∧ Admissible T e h (w' h) := by
    intro h
    unfold w'
    split
    next le =>
      refine ⟨⟨?_,fun r _ => targets h le r,by omega⟩,
        scalar_sum (fun a g => image_row z m q ⟨a,g,rfl⟩) (targets h le q)⟩
      exact pad_zero (.inl (.inl z)) (sum_one.mpr (.inr ⟨h,Nat.le_refl h,rfl⟩)) (by omega)
    next => exact ⟨t.neutral _,admissible_zero t _ _⟩
  obtain ⟨F,P,c⟩ := choose_modular m t s
  refine ⟨Tail (T 1) P,c.strict t,?_,?_,fun _ _ p => (c.upper t p).2.1⟩
  · intro x
    exact ⟨fun p _ => .inl (one.symm ▸ p),fun u => one ▸ c.upper t (fun n => sum_one.mpr (u n))⟩
  · intro h le
    have eq : w h = w' h := (ite_eq_left le).symm
    rw [eq]
    exact c.lower le

end

section
variable {G : Type u} [AddCommGroup G] {C U V : Set G} {X : Nat → Prop} {Q : Type v}
  {A : Q → Set G} {D : Set G} {w : Nat → G} {h k e : Nat} {x a : G}

theorem shift_image (t : G) (s : Image e U ⊆ Image e V) :
    Image e (Shift U t) ⊆ Image e (Shift V t) := by
  rintro _ ⟨b,u,rfl⟩
  obtain ⟨c,g,h⟩ := s ⟨b-t,u,rfl⟩
  refine ⟨c+t,?_,?_⟩
  · change c+t-t ∈ V
    rwa [add_sub_cancel_right]
  · change e • c = e • (b-t) at h
    change e • (c+t) = e • b
    rw [nsmul_add,h,← nsmul_add,sub_add_cancel]

theorem strict_shift {L : Nat → Set G} (s : Strict L) (a : G) :
    Strict (fun n => Shift (L n) a) := by
  intro q
  obtain ⟨d,z,u,v⟩ := s q
  refine ⟨fun _ p => d p,z+a,?_,?_⟩
  · change z+a-a ∈ L q
    rwa [add_sub_cancel_right]
  · change z+a-a ∉ L (q+1)
    rwa [add_sub_cancel_right]

structure Branch (C : Set G) (A : Q → Set G) (e : Nat) (D : Set G) (w : Nat → G)
    (L : Nat → Set G) : Prop where
  strict : Strict L
  core : ∀ x, x ∈ C ↔ ∀ n, x ∈ L n
  keep : ∀ h, 2 ≤ h → w h ∈ Persistent L h
  bound : ∀ h, Persistent L h ⊆ PersistOver A e D h

theorem branch [Infinite G] (f : C.Finite) (p : a ∈ C) (m : Modulus G e)
    (inc : ∀ q, C ⊆ A q) (targets : ∀ h, 2 ≤ h → ∀ q, w h ∈ Sums (A q) h)
    (q : Q) : ∃ L, Branch C A e (Image e (A q)) w L := by
  have flip : ∀ h : Nat, h • (-a) = -(h • a) := by
    intro h
    apply eq_neg_of_add_eq_zero_left
    rw [← nsmul_add,neg_add_cancel,nsmul_zero]
  let B := fun q => Shift (A q) (-a)
  let v := fun h => w h - h • a
  have i : ∀ q, Shift C (-a) ⊆ B q := fun q _ u => inc q u
  have t : ∀ h, 2 ≤ h → ∀ q, v h ∈ Sums (B q) h := by
    intro h le r
    apply (shift_sum (-a)).mpr
    unfold v
    rw [flip,sub_neg_eq_add,sub_add_cancel]
    exact targets h le r
  obtain ⟨L,s,c,l,u⟩ := shrink (shift_finite f _) (center p) m i t q
  refine ⟨fun n => Shift (L n) a,strict_shift s a,?_,?_,?_⟩
  · intro x
    have g : x ∈ Shift (Shift C (-a)) a ↔ ∀ n, x-a ∈ L n := c (x-a)
    rw [undo] at g
    exact g
  · intro h le n
    exact (shift_sum _).mpr (l h le n)
  · intro h x r j d
    have g : x-h • a ∈ Persistent L h := fun n => (shift_sum a).mp (r n)
    have o := (shift_sum (-a)).mp (u h g j (shift_image _ d))
    rwa [flip,sub_neg_eq_add,sub_add_cancel] at o

/-- Minimal elements among observed scalar images, ordered by inclusion. -/
def MinimalImages (e : Nat) (A : Q → Set G) : Set (Set G) :=
  {D | (∃ q, D = Image e (A q)) ∧ ∀ q, Image e (A q) ⊆ D → D ⊆ Image e (A q)}

theorem refine_image (m : Modulus G e) (A : Q → Set G) (q : Q) :
    ∃ D ∈ MinimalImages e A, D ⊆ Image e (A q) := by
  let P : Set (Set G) := {D | (∃ i, D = Image e (A i)) ∧ D ⊆ Image e (A q)}
  have finite : P.Finite := m.finite.powerset.subset
    (fun _ p => Set.Subset.trans p.2 (image_subset _ _))
  have t : P.Nonempty := ⟨Image e (A q),⟨q,rfl⟩,Set.Subset.rfl⟩
  obtain ⟨D,r⟩ := Set.Finite.exists_minimalFor id P finite t
  refine ⟨D,⟨r.1.1,?_⟩,r.1.2⟩
  intro j ij
  exact r.2 ⟨⟨j,rfl⟩,Set.Subset.trans ij r.1.2⟩ ij

/-- The indexing sets lie in a fixed finite lattice and are pairwise incomparable. -/
structure Index (C : Set G) (e : Nat) (I : Set (Set G)) : Prop where
  some : I.Nonempty
  finite : I.Finite
  bounds : ∀ D ∈ I, Image e C ⊆ D ∧ D ⊆ multiples G e
  anti : ∀ D ∈ I, ∀ F ∈ I, D ⊆ F → D = F

theorem minimal_index (m : Modulus G e) (inc : ∀ q, C ⊆ A q) (q : Q) :
    Index C e (MinimalImages e A) := by
  obtain ⟨D,p,_⟩ := refine_image m A q
  refine ⟨⟨D,p⟩,m.finite.powerset.subset ?_,?_,?_⟩
  · rintro _ ⟨⟨r,rfl⟩,_⟩
    exact image_subset _ _
  · rintro _ ⟨⟨r,rfl⟩,_⟩
    exact ⟨image_mono _ (inc r),image_subset _ _⟩
  · rintro _ ⟨⟨r,rfl⟩,_⟩ _ g sub
    exact Set.Subset.antisymm sub (g.2 r sub)

end

open ProductIntersections

section
variable {G : Type u} [AddCommGroup G] {C : Set G} {X : Nat → Prop} {Q : Type v}
  {I : Set (Set G)} {L : I → Nat → Set G} {e : Nat}

/-- One common core. Intersect the persistent sumsets across all branches
before testing equality at each order. -/
structure Bundle (C : Set G) (X : Nat → Prop) {I : Set (Set G)} (L : I → Nat → Set G) :
    Prop where
  strict : ∀ i, Strict (L i)
  core : ∀ i x, x ∈ C ↔ ∀ n, x ∈ L i n
  orders : ∀ h, X h ↔ 0 < h ∧ ∀ z, (∀ i, z ∈ Persistent (L i) h) ↔ z ∈ Sums C h

theorem to_bundle [Infinite G] (f : C.Finite) (b : C.Nonempty) (m : Modulus G e)
    (inf : General.InfiniteType Q)
    (family : General.InFamily Q (additive G) (fun z => z ∈ C) X) :
    ∃ (I : Set (Set G)) (L : I → Nat → Set G), Index C e I ∧ Bundle C X L := by
  obtain ⟨a,ca⟩ := b
  obtain ⟨q,_,_⟩ := inf []
  obtain ⟨P,_,r⟩ := family
  let A := fun q => {z | P q z}
  have inc : ∀ q, C ⊆ A q := fun q z p => (r.core z).mp p q
  have one : X 1 := (positive_shape f ⟨a,ca⟩ r.core r.orders).2.1
  have t : ∀ h, ∃ z, (2 ≤ h → ∀ q, z ∈ Sums (A q) h) ∧
      (0 < h → ¬ X h → z ∉ Sums C h) := by
    intro h
    by_cases o : 0 < h ∧ ¬ X h
    · obtain ⟨x,u,g⟩ := r.bad o
      exact ⟨x,fun _ q => (word_iff o.1).mp (g q),
        fun _ _ p => u ((word_iff o.1).mpr p)⟩
    · exact ⟨h • a,fun _ q => sum_repeat h (inc q ca),fun p d => False.elim (o ⟨p,d⟩)⟩
  let w := fun h => (t h).choose
  let I := MinimalImages e A
  have make : ∀ i : I, ∃ L, Branch C A e i.val w L := by
    intro i
    obtain ⟨j,s⟩ := i.property.1
    rw [s]
    exact branch f ca m inc (fun h => (t h).choose_spec.1) j
  let L := fun i => (make i).choose
  have g : ∀ i : I, Branch C A e i.val w (L i) := fun i => (make i).choose_spec
  refine ⟨I,L,minimal_index m inc q,fun i => (g i).strict,fun i => (g i).core,?_⟩
  intro h
  constructor
  · intro v
    obtain ⟨hp,ok⟩ := (r.orders h).mp v
    refine ⟨hp,fun z => ⟨?_,fun u i n => sum_mono u
      (fun x p => ((g i).core x).mp p n)⟩⟩
    intro u
    apply (word_iff hp).mp
    apply (ok z).mpr
    intro j
    obtain ⟨D,di,sub⟩ := refine_image m A j
    exact (word_iff hp).mpr ((g ⟨D,di⟩).bound h (u _) j sub)
  · rintro ⟨hp,v⟩
    apply Classical.byContradiction
    intro bad
    have le : 2 ≤ h := by
      by_cases h1 : h = 1
      · subst h
        exact False.elim (bad one)
      · omega
    exact (t h).choose_spec.2 hp bad ((v _).mp (fun i => (g i).keep h le))

theorem Bundle.indexed (r : Bundle C X L) (f : C.Finite) (j : I)
    (inf : General.InfiniteType Q) :
    General.InFamily Q (additive G) (fun z => z ∈ C) X := by
  let A : I × Nat → Family G := fun p z => z ∈ L p.1 p.2
  have cov : Covered (fun z => z ∈ C) :=
    ⟨fun _ => f.toFinset.toList,fun _ p => ⟨0,Finset.mem_toList.mpr (f.mem_toFinset.mpr p)⟩⟩
  have big : General.InfiniteType (I × Nat) := by
    intro F
    obtain ⟨p,_,u⟩ := General.infinite_range (f:=fun n => (j,n))
      (fun _ _ eq => congrArg Prod.snd eq) F
    exact ⟨p,True.intro,u⟩
  apply (General.countable_core big inf cov).mp
  refine ⟨A,?_,?_,?_⟩
  · let B : Nat → Family G := fun n z => z ∈ L j n
    have d : Decreasing B := by
      intro i k h
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
      induction t with
      | zero => exact fun _ u => u
      | succ t ih => exact fun z u => ih (by omega) z ((r.strict j (i+t)).1 u)
    have a : Asymptotic B := ⟨d,fun q => ⟨q,Nat.le_refl _,(r.strict j q).2⟩⟩
    intro F
    obtain ⟨P,⟨n,eq⟩,no⟩ := (original_chain.mpr a).2.1 F
    exact ⟨P,⟨(j,n),eq⟩,no⟩
  · exact fun x => ⟨fun p v => (r.core v.1 x).mp p v.2,
      fun p => (r.core j x).mpr (fun n => p (j,n))⟩
  · intro h
    rw [r.orders]
    constructor
    · rintro ⟨hp,g⟩
      refine ⟨hp,fun z => ⟨?_,?_⟩⟩
      · exact fun p i => (word_iff hp).mpr ((g z).mpr ((word_iff hp).mp p) i.1 i.2)
      · exact fun p => (word_iff hp).mpr ((g z).mp fun i n => (word_iff hp).mp (p (i,n)))
    · rintro ⟨hp,g⟩
      refine ⟨hp,fun z => ⟨?_,?_⟩⟩
      · exact fun p => (word_iff hp).mp ((g z).mpr fun i => (word_iff hp).mpr (p i.1 i.2))
      · exact fun p i n => (word_iff hp).mp ((g z).mp ((word_iff hp).mpr p) (i,n))

/-- A uniform finite antichain bound on the number of strict chains needed
to attain any indexed spectrum with this exact core. -/
theorem antichain_criterion [Infinite G] (f : C.Finite) (b : C.Nonempty) (m : Modulus G e)
    (inf : General.InfiniteType Q) :
    General.InFamily Q (additive G) (fun z => z ∈ C) X ↔
      ∃ (I : Set (Set G)) (L : I → Nat → Set G), Index C e I ∧ Bundle C X L := by
  refine ⟨to_bundle f b m inf,?_⟩
  rintro ⟨I,L,p,r⟩
  obtain ⟨D,d⟩ := p.some
  exact r.indexed f ⟨D,d⟩ inf

end

section
variable {G : Type u} [AddCommGroup G] {C : Set G} {X : Nat → Prop} {Q : Type v}
  {I : Set (Set G)} {L : I → Nat → Set G} {e : Nat}

/-- All indices must agree if the finite image has at most one missing value. -/
theorem Index.single (p : Index C e I) (small : (multiples G e \ Image e C).Subsingleton) :
    ∀ i j : I, i=j := by
  intro i j
  have narrow : ∀ i j : I, ¬ i.val ⊆ j.val → ∃ x ∈ multiples G e \ Image e C,
      x ∈ i.val ∧ x ∉ j.val := by
    intro a b no
    obtain ⟨x,u,v⟩ := Set.not_subset.mp no
    exact ⟨x,⟨(p.bounds _ a.property).2 u,fun t => v ((p.bounds _ b.property).1 t)⟩,u,v⟩
  apply Subtype.ext
  by_cases ij : i.val ⊆ j.val
  · exact p.anti _ i.property _ j.property ij
  by_cases ji : j.val ⊆ i.val
  · exact (p.anti _ j.property _ i.property ji).symm
  obtain ⟨x,u,t,_⟩ := narrow i j ij
  obtain ⟨y,v,_,r⟩ := narrow j i ji
  exact False.elim (r (small u v ▸ t))

theorem Bundle.single (r : Bundle C X L) (p : Index C e I)
    (small : (multiples G e \ Image e C).Subsingleton) :
    InFamily (additive G) (fun z => z ∈ C) X := by
  obtain ⟨D,u⟩ := p.some
  let i : I := ⟨D,u⟩
  have g : Chain C X (L i) := by
    refine ⟨r.strict i,r.core i,?_⟩
    intro h hp
    rw [r.orders h]
    refine ⟨?_,fun v => ⟨hp,?_⟩⟩
    · intro v z
      exact ⟨fun w => (v.2 z).mp (fun j => p.single small i j ▸ w),
        fun w => (v.2 z).mpr w i⟩
    · intro z
      exact ⟨fun w => (v z).mp (w i),fun w j => p.single small i j ▸ (v z).mpr w⟩
  exact g.original (fun t => Nat.lt_irrefl 0 (((r.orders 0).mp t).1))

theorem indexed_of_chain (f : C.Finite) (inf : General.InfiniteType Q)
    (p : InFamily (additive G) (fun z => z ∈ C) X) :
    General.InFamily Q (additive G) (fun z => z ∈ C) X := by
  obtain ⟨A,a,r,s⟩ := p
  have cover : Covered (fun z => z ∈ C) :=
    ⟨fun _ => f.toFinset.toList,fun _ e => ⟨0,Finset.mem_toList.mpr (f.mem_toFinset.mpr e)⟩⟩
  have big : General.InfiniteType Nat := by
    intro F
    obtain ⟨n,_,u⟩ := Set.infinite_univ.exists_notMem_finite (List.finite_toSet F)
    exact ⟨n,True.intro,u⟩
  exact (General.countable_core big inf cover).mp ⟨A,a.2.1,fun z => (r z).symm,s⟩

theorem one_missing [Infinite G] (f : C.Finite) (b : C.Nonempty)
    (inf : General.InfiniteType Q) (m : Modulus G e)
    (small : (multiples G e \ Image e C).Subsingleton) :
    General.InFamily Q (additive G) (fun z => z ∈ C) X ↔
    InFamily (additive G) (fun z => z ∈ C) X := by
  refine ⟨?_,indexed_of_chain f inf⟩
  intro v
  obtain ⟨I,L,p,r⟩ := to_bundle f b m inf v
  exact r.single p small

/-- Holds in particular for torsion-free groups, and for vector spaces
over finite fields. The nonempty finite core is prescribed exactly. -/
theorem regular_equal [Infinite G] (f : C.Finite) (b : C.Nonempty)
    (inf : General.InfiniteType Q) (reg : Regular G) :
    General.InFamily Q (additive G) (fun z => z ∈ C) X ↔
    InFamily (additive G) (fun z => z ∈ C) X := by
  obtain ⟨e,m⟩ := modulus_exists G
  apply one_missing f b inf m
  rintro _ ⟨⟨x,rfl⟩,_⟩ _ ⟨⟨y,rfl⟩,_⟩
  exact (reg e m.finite x).trans (reg e m.finite y).symm

end

#print axioms antichain_criterion
#print axioms one_missing
#print axioms regular_equal
#print axioms shrink
#print axioms branch

end Compression
end AbelianSpectra
