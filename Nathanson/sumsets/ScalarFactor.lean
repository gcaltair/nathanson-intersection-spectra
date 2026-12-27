import ScalarCenter
import Mathlib.Algebra.Group.Prod

/-!
# Finite direct factors

A finite factor never changes the decreasing problem for a nonempty
finite core. If it is annihilated by the modulus, the unrestricted
indexed problem is unchanged as well.
-/
set_option autoImplicit false
namespace AbelianSpectra.Scalar
open Indexed Nathanson
universe u v w
variable {G : Type u} [AddCommGroup G] {H : Type v} [AddCommGroup H]
    {f : G →+ H} {C : Set G} {a : G} {e N h : Nat} {U : Nat → Set G}
    {Y : Set Nat}

theorem map_forced (i : Function.Injective f)
    (a : f '' multiples G e = multiples H e) (p : Input U) :
    Forced e (fun h => f '' U h) h = f '' Forced e U h := by
  ext y
  constructor
  · intro r
    have t : y∈Rows e (fun h => f '' U h) (f '' multiples G e) h :=
      r _ (map_fits f (maximal e p))
    rw [rows_map] at t
    obtain ⟨x,_,rfl⟩ := t
    refine ⟨x,?_,rfl⟩
    intro D u
    have s : f x∈Rows e (fun h => f '' U h) (f '' D) h := r _ (map_fits f u)
    rw [rows_map] at s
    obtain ⟨z,b,g⟩ := s
    exact i g ▸ b
  rintro ⟨x,t,rfl⟩ E s
  let D := {z | z∈multiples G e ∧ f z∈E}
  have eq : f '' D=E := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨_,g,rfl⟩
      exact g.2
    intro y l
    obtain ⟨z,g,rfl⟩ := (show y∈f '' multiples G e from a.symm ▸ s.1 l)
    exact ⟨z,⟨g,l⟩,rfl⟩
  have d : Fits e U D := by
    refine ⟨fun _ g => g.1,?_⟩
    intro k z l
    apply (membership i).mp
    rw [map_nsmul,eq]
    exact s.2 k _ ⟨z,l,rfl⟩
  change f x∈Rows _ _ _ h
  rw [←eq,rows_map]
  exact ⟨x,t D d,rfl⟩

theorem index_map (i : Function.Injective f)
    (a : f '' multiples G e = multiples H e) (s : C.Finite) :
    IndexTest (f '' C) e N Y ↔ IndexTest C e N Y := by
  have g (w : Nat → G) :
      Clean (f '' C) Y (Forced e (Seed (f '' C) Y (f ∘ w))) ↔
      Clean C Y (Forced e (Seed C Y w)) := by
    rw [seed_map,show Forced e (fun h => f '' Seed C Y w h)=
      fun h => f '' Forced e (Seed C Y w) h from
      funext fun _ => map_forced i a (seed_input s),clean_map i]
  constructor
  · rintro ⟨v,p,c⟩
    obtain ⟨w,t,rfl⟩ := pick_lift i p
    exact ⟨w,t,(g w).mp c⟩
  rintro ⟨w,p,c⟩
  exact ⟨_,(pick_map i).mpr p,(g w).mpr c⟩

theorem index_embedding [Infinite G] [Infinite H] (Q : Type w) [Infinite Q]
    (i : Function.Injective f) (s : C.Finite) (z : 0∈C)
    (m : Modulus G e) (n : Modulus H e) (a : f '' multiples G e = multiples H e) :
    SumH Q (f '' C)=SumH Q C := by
  obtain ⟨N,t⟩ := cutoff_exists s z 0
  ext X
  rw [(intrinsic Q n (s.image f) ⟨0,z,map_zero f⟩ (map_cutoff i z t) X).1,
    (intrinsic Q m s z t X).1,index_map i a s]

abbrev embed (G : Type u) [AddCommGroup G] (K : Type v) [AddCommGroup K] :
    G →+ G × K := AddMonoidHom.inl G K

theorem embed_inj (G : Type u) [AddCommGroup G] (K : Type v) [AddCommGroup K] :
    Function.Injective (embed G K) :=
  fun _ _ t => congrArg Prod.fst t

theorem modulus_product (K : Type v) [AddCommGroup K] [Finite K] (m : Modulus G e) :
    Modulus (G × K) e := by
  constructor
  · apply (finite_mix Prod.mk m.finite (Set.finite_univ (α:=K))).subset
    rintro _ ⟨x,rfl⟩
    exact ⟨_,⟨x.1,rfl⟩,_,Set.mem_univ _,rfl⟩
  intro n t
  apply m.divides
  apply (t.image Prod.fst).subset
  rintro _ ⟨x,rfl⟩
  exact ⟨_,⟨(x,0),rfl⟩,rfl⟩

theorem chain_factor [Infinite G] (K : Type v) [AddCommGroup K] [Finite K]
    (s : C.Finite) (r : a∈C) : SumHstar (embed G K '' C)=SumHstar C := by
  obtain ⟨_,m⟩ := modulus_exists G
  rw [(translate Nat (s.image (embed G K)) (show embed G K a∈embed G K '' C from ⟨a,r,rfl⟩)).2,
    shifted,(translate Nat s r).2]
  apply chain_embedding (embed_inj G K) (shift_finite s _) (center r) m (modulus_product K m)
  rintro x _ ⟨b,u⟩
  exact ⟨b.1,congrArg Prod.fst u⟩

theorem index_factor [Infinite G] (Q : Type w) [Infinite Q]
    (K : Type v) [AddCommGroup K] [Finite K]
    (s : C.Finite) (r : a∈C) (m : Modulus G e) (k : ∀ y : K, e • y=0) :
    SumH Q (embed G K '' C)=SumH Q C := by
  rw [(translate Q (s.image (embed G K)) (show embed G K a∈embed G K '' C from ⟨a,r,rfl⟩)).1,
    shifted,(translate Q s r).1]
  apply index_embedding Q (embed_inj G K) (shift_finite s _) (center r) m (modulus_product K m)
  ext y
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_,(map_nsmul (embed G K) e x).symm⟩
  rintro ⟨b,rfl⟩
  exact ⟨_,⟨b.1,rfl⟩,Prod.ext rfl (k b.2).symm⟩

#print axioms index_embedding
#print axioms modulus_product
#print axioms chain_factor
#print axioms index_factor
end AbelianSpectra.Scalar
