import FiniteObstructions
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Order.Preorder.Finite

/-!
Independent statement of Problems 2 and 6 with mathlib sets, pointwise
set multiplication, range infinitude and indexed intersections. We
start the sequence at zero. The n-th positive power is formed with n
factors and requires no identity element.
-/
set_option autoImplicit false
namespace Nathanson
open scoped Pointwise
open ProductIntersections
universe u v
variable {S : Type u} {Q : Type v}

theorem unbounded_iff (C : Set S) : Unbounded (fun x => x ∈ C) ↔ C.Infinite := by
  constructor
  · intro t f
    obtain ⟨z,p,n⟩ := t f.toFinset.toList
    exact n (Finset.mem_toList.mpr (f.mem_toFinset.mpr p))
  · intro b L
    exact b.exists_notMem_finite L.finite_toSet

theorem infinite_iff : General.InfiniteType Q ↔ Infinite Q :=
  (unbounded_iff (Set.univ : Set Q)).trans Set.infinite_univ_iff

theorem range_iff (A : Q → Set S) : General.Varies (fun q x => x ∈ A q) ↔ (Set.range A).Infinite := by
  rw [←unbounded_iff]
  constructor
  · intro h L
    obtain ⟨_,⟨q,rfl⟩,n⟩ := h (L.map (fun B z => z ∈ B))
    exact ⟨A q,⟨q,rfl⟩,fun e => n (List.mem_map.mpr ⟨_,e,rfl⟩)⟩
  · intro h L
    obtain ⟨_,⟨q,rfl⟩,n⟩ := h (L.map (fun b => {z | b z}))
    exact ⟨_,⟨q,rfl⟩,fun e => n (List.mem_map.mpr ⟨_,e,rfl⟩)⟩

def Chain (A : Nat → Set S) : Prop :=
  (∀ n, A (n+1) ⊆ A n) ∧ {n | A (n+1) ≠ A n}.Infinite

theorem change_iff (D : Set Nat) : D.Infinite ↔ ∀ n, ∃ k, n ≤ k ∧ k ∈ D := by
  constructor
  · intro f n
    obtain ⟨k,p,z⟩ := f.exists_notMem_finite (List.range n).finite_toSet
    exact ⟨k,Nat.le_of_not_gt fun e => z (List.mem_range.mpr e),p⟩
  · intro u b
    obtain ⟨k,t⟩ := b.bddAbove
    obtain ⟨j,l,r⟩ := u (k+1)
    have := t r
    omega

theorem chain_iff (A : Nat → Set S) : Chain A ↔ OriginalChain (fun q x => x ∈ A q) := by
  rw [Chain,change_iff,original_chain]
  constructor
  · rintro ⟨s,p⟩
    constructor
    · intro i j u
      induction j with
      | zero =>
        have : i=0 := by omega
        subst i
        exact fun _ => id
      | succ j ih =>
        by_cases f : i=j+1
        · subst i; exact fun _ => id
        exact fun z t => ih (by omega) z (s j t)
    · intro n
      obtain ⟨k,l,e⟩ := p n
      refine ⟨k,l,Classical.byContradiction fun no => ?_⟩
      exact e (Set.Subset.antisymm (s k) (fun z b =>
        Classical.byContradiction fun t => no ⟨z,b,t⟩))
  · rintro ⟨d,p⟩
    refine ⟨fun i _ g => d _ _ (Nat.le_succ i) _ g,fun n => ?_⟩
    obtain ⟨k,l,z,a,b⟩ := p n
    exact ⟨k,l,fun t => b (by change z ∈ A (k+1); rw [show A (k+1)=A k from t]; exact a)⟩

variable [Semigroup S]
def law (S : Type u) [Semigroup S] : SemigroupOn S := ⟨(·*·),mul_assoc⟩

def power (C : Set S) : Nat → Set S
| 0 => ∅
| 1 => C
| n+2 => power C (n+1) * C

theorem word_next {C : Set S} {n : Nat} {z : S} :
    Word (law S).op (fun x => x ∈ C) (n+2) z ↔
    ∃ a, Word (law S).op (fun x => x ∈ C) (n+1) a ∧ ∃ b ∈ C, a*b=z := by
  constructor
  · rintro ⟨_,l,⟨a,L,rfl,rfl⟩,m⟩
    rcases List.eq_nil_or_concat L with rfl | ⟨U,b,rfl⟩
    · simp at l
    rw [List.concat_eq_append] at l m ⊢
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    refine ⟨U.foldl (law S).op a,⟨a::U,?_,⟨a,U,rfl,rfl⟩,?_⟩,b,m b (by simp),rfl⟩
    · simp at l ⊢
      omega
    exact fun z p => m z (List.mem_append_left [b] p)
  · rintro ⟨_,t,b,p,rfl⟩
    exact t.snoc p

theorem as_power (C : Set S) (h : Nat) (z : S) :
    z ∈ power C h ↔ Word (law S).op (fun x => x ∈ C) h z := by
  induction h generalizing z with
  | zero =>
    refine ⟨fun p => False.elim p,?_⟩
    rintro ⟨_,l,⟨_,_,rfl,_⟩,_⟩
    simp at l
  | succ h ih =>
    cases h with
    | zero => exact Word.one.symm
    | succ n =>
      rw [power,Set.mem_mul,word_next]
      exact exists_congr fun a => and_congr (ih a) Iff.rfl

def Spectrum (A : Q → Set S) : Set Nat :=
  {h | 0<h ∧ power (⋂ q, A q) h = ⋂ q, power (A q) h}

def H (Q : Type v) (C : Set S) : Set (Set Nat) :=
  {X | ∃ A : Q → Set S, (Set.range A).Infinite ∧ (⋂ q, A q)=C ∧ Spectrum A=X}

def Hstar (C : Set S) : Set (Set Nat) :=
  {X | ∃ A : Nat → Set S, Chain A ∧ (⋂ q, A q)=C ∧ Spectrum A=X}

variable {X : Set Nat} {C : Set S}

theorem data_iff (A : Q → Set S) :
    ((⋂ q, A q)=C ∧ Spectrum A=X) ↔ General.Realizes (law S).op (fun z => z ∈ C) (fun h => h ∈ X) (fun q z => z ∈ A q) := by
  constructor
  · rintro ⟨rfl,rfl⟩
    refine ⟨fun _ => Set.mem_iInter,fun h => ?_⟩
    change (0<h ∧ power (⋂ q, A q) h = ⋂ q, power (A q) h) ↔ _
    exact and_congr Iff.rfl ((Set.ext_iff).trans (forall_congr' fun z => by
      simp only [Set.mem_iInter,as_power]))
  · intro r
    have c : (⋂ q, A q)=C := Set.ext fun z => Set.mem_iInter.trans (r.core z).symm
    refine ⟨c,Set.ext fun h => ?_⟩
    change (0<h ∧ power (⋂ q, A q) h = ⋂ q, power (A q) h) ↔ h ∈ X
    rw [c,r.orders]
    exact and_congr Iff.rfl ((Set.ext_iff).trans (forall_congr' fun z => by
      simp only [Set.mem_iInter,as_power]))

theorem two_iff : X ∈ H Q C ↔ General.InFamily Q (law S) (fun z => z ∈ C) (fun h => h ∈ X) := by
  constructor
  · rintro ⟨A,v,c⟩
    exact ⟨_,(range_iff A).mpr v,(data_iff A).mp c⟩
  · rintro ⟨B,v,c⟩
    let A := fun q => {z | B q z}
    exact ⟨A,(range_iff A).mp v,(data_iff A).mpr c⟩

theorem six_iff : X ∈ Hstar C ↔ InFamily (law S) (fun z => z ∈ C) (fun h => h ∈ X) := by
  constructor
  · rintro ⟨A,v,c⟩
    have r := (data_iff A).mp c
    exact ⟨_,(chain_iff A).mp v,fun z => (r.core z).symm,r.orders⟩
  · rintro ⟨B,v,c,t⟩
    let A := fun q => {z | B q z}
    exact ⟨A,(chain_iff A).mpr v,(data_iff A).mpr ⟨fun z => (c z).symm,t⟩⟩

theorem problem_two [Infinite Q] :
    X ∈ H Q C ↔ (Set.univ \ C).Infinite ∧ 0 ∉ X ∧ 1 ∈ X ∧
      General.AdmitsColors Q (law S).op (fun z => z ∈ C) (fun h => h ∈ X) := by
  rw [two_iff,General.obstruction_test _ _ _ (infinite_iff.mpr inferInstance)]
  have v : Set.univ \ C = {z | z ∉ C} := by ext z; simp
  rw [v,←unbounded_iff]
  rfl

theorem problem_six :
    X ∈ Hstar C ↔ ∃ B : Set S, B ⊆ Cᶜ ∧ B.Infinite ∧
      ∀ h, h ∈ X ↔ 0 < h ∧ ∀ x, x ∉ power C h →
        ∃ n, ¬ Pack (law S).op (fun z => z ∈ C) h x n (fun z => z ∈ B) := by
  rw [six_iff,ProductIntersections.problem_six]
  simp only [as_power]
  constructor
  · rintro ⟨B,b,u,e⟩
    exact ⟨{z | B z},fun _ t => b _ t,(unbounded_iff _).mp u,e⟩
  · rintro ⟨B,b,u,e⟩
    exact ⟨fun z => z ∈ B,fun _ t => b t,(unbounded_iff _).mpr u,e⟩

#print axioms problem_six
#print axioms two_iff
#print axioms six_iff
#print axioms problem_two
end Nathanson
