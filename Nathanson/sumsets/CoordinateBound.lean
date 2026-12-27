import LetterBound
import SmallZero

/-!
# Effective horizon from a list of coordinates

The coordinates are required only in a group that contains a model of
the centered core. The ambient group need not possess integer coordinates.
-/
set_option autoImplicit false
namespace AbelianSpectra.Difference
open Scalar Nathanson
universe u v w t
variable {G : Type u} [AddCommGroup G] {H : Type v} [AddCommGroup H]
    {K : Type w} [AddCommGroup K] [Fintype K] {C : Set G}
    {r M e : Nat} {f : G →+ H}

def width (r M k n : Nat) := max 2 ((n-1)*(SmallZero.bound r M k-1))

structure Data (C : Set G) (p : Fin r → G →+ Int) (q : G →+ K) (M : Nat) : Prop where
  faithful : ∀ x, (∀ i, p i x=0) → q x=0 → x=0
  diameter : ∀ a∈C, ∀ b∈C, ∀ i, (p i a-p i b).natAbs≤M

variable {p : Fin r → G →+ Int} {q : G →+ K}

theorem Data.small (d : Data C p q M) : Short C (SmallZero.bound r M (Fintype.card K)) := by
  intro L n z a
  apply SmallZero.short p q d.faithful L n z
  intro x g i
  obtain ⟨y,t,w,u,rfl⟩ := a x g
  rw [map_sub]
  exact d.diameter y t w u i

theorem Data.cut (d : Data C p q M) (s : C.Finite) (z : 0∈C) :
    Cutoff C 0 (width r M (Fintype.card K) s.toFinset.card) :=
  d.small.cutoff z s

theorem Data.in_ambient (d : Data C p q M) (s : C.Finite) (z : 0∈C)
    (i : Function.Injective f) :
    Cutoff (f '' C) 0 (width r M (Fintype.card K) s.toFinset.card) :=
  map_cutoff i z (d.cut s z)

theorem Data.classify [Infinite H] (Q : Type t) [Infinite Q]
    (d : Data C p q M) (s : C.Finite) (z : 0∈C)
    (i : Function.Injective f) (m : Modulus H e) (X : Set Nat) :
    let N := width r M (Fintype.card K) s.toFinset.card
    (X∈SumH Q (f '' C) ↔ InitialTail (fun h => h∈X) N ∧ IndexTest (f '' C) e N (X∩upto N)) ∧
    (X∈SumHstar (f '' C) ↔ InitialTail (fun h => h∈X) N ∧ ChainTest (f '' C) e N (X∩upto N)) :=
  intrinsic Q m (s.image f) ⟨0,z,map_zero f⟩ (d.in_ambient s z i) X

theorem product_bound {C : Set ((Fin r → Int) × K)}
    (s : C.Finite) (z : 0∈C) (b : ∀ a∈C, ∀ b∈C, ∀ i, (a.1 i-b.1 i).natAbs≤M) :
    Cutoff C 0 (width r M (Fintype.card K) s.toFinset.card) := by
  let p : Fin r → ((Fin r → Int) × K) →+ Int :=
    fun i => ⟨⟨fun x => x.1 i,rfl⟩,fun _ _ => rfl⟩
  let q := AddMonoidHom.snd (Fin r → Int) K
  have d : Data C p q M := ⟨fun _ a t => Prod.ext (funext a) t,b⟩
  exact d.cut s z

#print axioms Data.cut
#print axioms Data.classify
#print axioms product_bound
end AbelianSpectra.Difference
