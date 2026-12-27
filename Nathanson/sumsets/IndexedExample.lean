import AmbientExample

/-!
# The distinction between arbitrary and decreasing families is genuine

The direct copy of the ten-point configuration of AmbientExample in the
same group attains all orders except 2 using a general family. A single
decreasing sequence with that core cannot do this.
-/

set_option autoImplicit false
namespace AbelianSpectra.Example
universe u v

section
variable {G : Type u} [AddCommGroup G] {C : Set G} {y u : G} {h : Nat} {z : G}

/-- Detect a cancelling pair by a projection. Its two terms may be
repeated arbitrarily, including more times than the order of the tag. -/
structure Tag (C : Set G) (y u : G) (p : G →+ G) : Prop where
  core : ∀ c ∈ C, p c = 0
  target : p y = 0
  mark : p u = u
  faithful : ∀ i j : Nat, i • u = j • u → i • y = j • y

def Plain (C : Set G) (y : G) := C ∪ {y}
def Marked (C : Set G) (y u : G) := C ∪ ({u} ∪ {y-u})

theorem killed_sum {p : G →+ G} (c : ∀ x ∈ C, p x = 0) (s : z ∈ Sums C h) :
    p z = 0 := by
  induction h generalizing z with
  | zero => rw [sum_zero.mp s,p.map_zero]
  | succ h ih =>
    obtain ⟨a,t,b,r,rfl⟩ := sum_succ.mp s
    rw [p.map_add,c a t,ih r,zero_add]

theorem map_many {H : Type v} [AddCommGroup H] (p : G →+ H) (n : Nat) (x : G) : p (n • x) = n • p x := by
  induction n with
  | zero => rw [zero_nsmul,zero_nsmul,p.map_zero]
  | succ n ih => rw [succ_nsmul,succ_nsmul,p.map_add,ih]

theorem marked_bound {p : G →+ G} (t : Tag C y u p) (r : Table (Extra C 2 y))
    (a : z ∈ Sums (Plain C y) h) (b : z ∈ Sums (Marked C y u) h) :
    z ∈ Extra C 2 y h := by
  have kill : p z=0 := by
    apply killed_sum _ a
    rintro x (q | q)
    · exact t.core x q
    · change x=y at q
      exact q.symm ▸ t.target
  obtain ⟨k,m,c,x,km,rfl,s,g⟩ := sum_split b
  obtain ⟨i,j,v,w,ij,rfl,q,o⟩ := sum_split g
  rw [sum_singleton q,sum_singleton o] at kill ⊢
  have eq : i • u = j • u := by
    rw [p.map_add,killed_sum t.core s,zero_add,nsmul_sub,p.map_add,p.map_sub,
      map_many,map_many,map_many,t.mark,t.target,nsmul_zero] at kill
    exact sub_eq_zero.mp (by rw [sub_eq_add_neg,← zero_sub]; exact kill)
  have contrib : i • u + j • (y-u) = min i j • y := by
    rw [nsmul_sub,eq,show j • u + (j • y - j • u) = j • y by abel]
    rcases Nat.le_total i j with le | le
    · rw [Nat.min_eq_left le,t.faithful i j eq]
    · rw [Nat.min_eq_right le]
  rw [contrib]
  exact r.raise (r.plus _ _ _ _ (.inl s) (r.multiple (x:=y) (h:=2)
    (.inr ⟨rfl,rfl⟩) (min i j))) (by omega)

theorem common_pair (zero : 0 ∈ C) (y : G) : y ∈ Sums (Plain C y) 2 :=
  pad_zero (.inl zero) (sum_one.mpr (.inr rfl)) (by omega)

theorem tagged_pair (y u : G) : y ∈ Sums (Marked C y u) 2 :=
  sum_succ.mpr ⟨u,.inr (.inl rfl),y-u,sum_one.mpr (.inr (.inr rfl)),by abel⟩

end

open ProductIntersections

section
variable {G : Type u} [AddCommGroup G] [Infinite G] {C : Set G} {y u : G} {h : Nat}
  {z : G} {Q : Type v}

theorem two_sets {p : G →+ G} (t : Tag C y u p) (iso : Isolated {0} 2 2 C y)
    (inf : General.InfiniteType Q) :
    General.InFamily Q (additive G) (fun z => z ∈ C) ExceptTwo := by
  classical
  obtain ⟨q,_,_⟩ := inf []
  obtain ⟨j,_,ne⟩ := inf [q]
  let A := fun i : Q => if i=q then Plain C y else Marked C y u
  have left : A q = Plain C y := ite_eq_left rfl
  have right : A j = Marked C y u := ite_eq_right (fun h => ne (List.mem_singleton.mpr h))
  have inc : ∀ i, C ⊆ A i := by
    intro i a g
    unfold A
    split <;> exact .inl g
  have table := iso.table (by omega)
  have upper : ∀ k, k≠2 → ∀ b, (∀ i, b ∈ Sums (A i) k) → b ∈ Sums C k := by
    intro k nk b g
    have v := marked_bound t table (left ▸ g q) (right ▸ g j)
    exact v.resolve_right (fun a => nk a.1)
  have lower : ∀ i, y ∈ Sums (A i) 2 := by
    intro i
    unfold A
    split
    · exact common_pair iso.zero y
    · exact tagged_pair y u
  have r : General.Realizes (additive G).op (fun z => z ∈ C) ExceptTwo
      (fun i z => z ∈ A i) := by
    refine ⟨fun z => ⟨fun g i => inc i g,
      fun v => sum_one.mp (upper 1 (by omega) z fun i => sum_one.mpr (v i))⟩,?_⟩
    intro h
    constructor
    · rintro ⟨hp,n2⟩
      refine ⟨hp,fun x => ⟨fun g i => g.mono fun _ v => inc i v,?_⟩⟩
      exact fun g => (word_iff hp).mpr (upper h n2 x (fun i => (word_iff hp).mp (g i)))
    · rintro ⟨hp,g⟩
      refine ⟨hp,?_⟩
      rintro rfl
      have no := iso.gap 0 rfl
      rw [sub_zero] at no
      exact no ((word_iff hp).mp ((g y).mpr fun i => (word_iff hp).mpr (lower i)))
  apply r.extend inf
  intro F
  obtain ⟨a,_,o⟩ := Set.infinite_univ.exists_notMem_finite
    (iso.finite.union (List.finite_toSet F))
  exact ⟨a,fun p => o (.inl p),fun p => o (.inr p)⟩

end

def keepSecond : Ambient →+ Ambient where
  toFun x := (0,x.2)
  map_zero' := rfl
  map_add' := by intro x y; simp

theorem actual_tag : Tag (points direct) (direct ones) (inside ones) keepSecond := by
  refine ⟨?_,rfl,rfl,?_⟩
  · rintro _ ⟨i,rfl⟩
    rfl
  · intro i j eq
    rw [← map_many inside,← map_many inside] at eq
    rw [← map_many direct,← map_many direct]
    exact congrArg direct (inside_inj eq)

/-- With the same G and C, order 2 can be the only failure for arbitrary
families of any infinite cardinality, but not for a decreasing sequence. -/
theorem indexed_gap {Q : Type v} (inf : General.InfiniteType Q) :
    General.InFamily Q (additive Ambient) (fun z => z ∈ points direct) ExceptTwo ∧
    ¬ InFamily (additive Ambient) (fun z => z ∈ points direct) ExceptTwo := by
  exact ⟨two_sets actual_tag (isolated_map same_group.2.1) inf,
    same_group.2.2.2.2.2⟩

#print axioms indexed_gap
#print axioms two_sets
#print axioms marked_bound

end AbelianSpectra.Example
