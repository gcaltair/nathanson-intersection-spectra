import AbelianSpectra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Sort

/-!
# Initial sums arranged by height

Two orders on the letters give opposite bounds on the averages of the
initial sums. We work over an arbitrary additive commutative group.
-/
set_option autoImplicit false
namespace AbelianSpectra.Strip
universe u v
variable {G : Type u} [AddCommGroup G] {C : Set G} {x a : G}
  {i j k h : Nat} {U V : List G} {H : G →+ Int}

def Letters (C : Set G) (U : List G) := ∀ y ∈ U, y ∈ C

def part (U : List G) (i : Nat) := (U.take i).sum

theorem part_add (U : List G) (i : Nat) : part U i + (U.drop i).sum = U.sum := by
  rw [part,←List.sum_append,List.take_append_drop]

theorem part_in (p : Letters C U) (l : i ≤ U.length) : part U i ∈ Sums C i :=
  ⟨U.take i,List.length_take_of_le l,fun _ m => p _ (List.take_subset i U m),rfl⟩

theorem rest_in (p : Letters C U) (i : Nat) :
    (U.drop i).sum ∈ Sums C (U.length-i) :=
  ⟨U.drop i,List.length_drop,fun _ m => p _ (List.drop_subset i U m),rfl⟩

theorem part_diff (p : Letters C U) (ij : i ≤ j) (l : j ≤ U.length) :
    ∃ z ∈ Sums C (j-i), part U j = part U i + z := by
  have u := rest_in (U:=U.take j) (C:=C) (fun _ m => p _ (List.take_subset j U m)) i
  rw [List.length_take_of_le l] at u
  have r := part_add (U.take j) i
  rw [part,List.take_take,min_eq_left ij] at r
  exact ⟨_,u,r.symm⟩

theorem low_sum {d : Int} (l : ∀ c ∈ C, d ≤ H c) (s : x ∈ Sums C h) : (h:Int)*d ≤ H x := by
  induction h generalizing x with
  | zero => simp [sum_zero.mp s]
  | succ n ih =>
    obtain ⟨y,p,z,q,rfl⟩ := sum_succ.mp s
    rw [map_add,Nat.cast_succ,add_mul,one_mul,add_comm (↑n * d)]
    exact add_le_add (l _ p) (ih q)

theorem high_sum {d : Int} (l : ∀ c ∈ C, H c ≤ d) (s : x ∈ Sums C h) : H x ≤ (h:Int)*d := by
  induction h generalizing x with
  | zero => simp [sum_zero.mp s]
  | succ n ih =>
    obtain ⟨y,p,z,q,rfl⟩ := sum_succ.mp s
    rw [map_add,Nat.cast_succ,add_mul,one_mul,add_comm (↑n * d)]
    exact add_le_add (l _ p) (ih q)

theorem cross (p : ∀ y ∈ U, ∀ z ∈ V, H y ≤ H z) :
    (V.length:Int)*H U.sum ≤ (U.length:Int)*H V.sum := by
  induction U with
  | nil => simp
  | cons y U ih =>
    have b : (V.length:Int)*H y ≤ H V.sum := low_sum (C:={z | z ∈ V})
      (p y (by simp)) ⟨V,rfl,fun _ w => w,rfl⟩
    have c := ih (fun z w => p z (List.mem_cons_of_mem _ w))
    rw [List.length_cons,List.sum_cons,map_add,Nat.cast_succ]
    linarith

theorem initial_le (l : i ≤ U.length)
    (p : U.Pairwise fun a b => H a ≤ H b) :
    (U.length:Int)*H (part U i) ≤ (i:Int)*H U.sum := by
  have r : (U.take i ++ U.drop i).Pairwise (fun a b => H a ≤ H b) := by
    rwa [List.take_append_drop]
  have b := cross (H:=H) (List.pairwise_append.mp r).2.2
  rw [List.length_take_of_le l,List.length_drop,Nat.cast_sub l] at b
  rw [←part_add U i,map_add,part]
  linarith

theorem initial_ge (l : i ≤ U.length)
    (p : U.Pairwise fun a b => H b ≤ H a) :
    (i:Int)*H U.sum ≤ (U.length:Int)*H (part U i) := by
  have r : (U.take i ++ U.drop i).Pairwise (fun a b => H b ≤ H a) := by
    rwa [List.take_append_drop]
  have b := cross (H:=H) (U:=U.drop i) (V:=U.take i)
    (fun y hy z hz => (List.pairwise_append.mp r).2.2 z hz y hy)
  rw [List.length_take_of_le l,List.length_drop,Nat.cast_sub l] at b
  rw [←part_add U i,map_add,part]
  linarith

theorem ordered (H : G →+ Int) (s : x ∈ Sums C h) :
    ∃ L : List G, Letters C L ∧ L.length=h ∧ L.sum=x ∧
      L.Pairwise fun a b => H a ≤ H b := by
  obtain ⟨U,h,p,rfl⟩ := s
  let f (y z : G) := decide (H y ≤ H z)
  have a := List.mergeSort_perm U f
  refine ⟨_,fun _ q => p _ (a.mem_iff.mp q),a.length_eq.trans h,a.sum_eq,?_⟩
  have t : ∀ y z w, f y z = true → f z w = true → f y w = true :=
    fun _ _ _ r s => decide_eq_true ((of_decide_eq_true r).trans (of_decide_eq_true s))
  have b : ∀ y z, (f y z || f z y) = true := fun y z => by
    simp only [f,Bool.or_eq_true,decide_eq_true_eq]
    exact le_total _ _
  simpa only [f,decide_eq_true_eq] using List.pairwise_mergeSort t b U

theorem descending (H : G →+ Int) (s : x ∈ Sums C h) :
    ∃ L : List G, Letters C L ∧ L.length=h ∧ L.sum=x ∧
      L.Pairwise fun a b => H b ≤ H a := by
  obtain ⟨L,l,n,v,r⟩ := ordered (-H) s
  exact ⟨L,l,n,v,by simpa using r⟩

end AbelianSpectra.Strip
