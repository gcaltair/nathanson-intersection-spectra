import CyclicTags
import StripExamples

/-!
# A finite cyclic extension attains the largest possible indexed family

For a finite nonempty core, one finite cyclic factor attains in Problem 2
every spectrum possible under every embedding into an infinite abelian
group. Problem 6 is unchanged by this factor. Adding one infinite cyclic
factor instead attains the same upper bound in both problems.
-/
set_option autoImplicit false
namespace AbelianSpectra.Auxiliary
open Scalar Nathanson Digits
universe u v w t
variable {G : Type u} [AddCommGroup G] {H : Type v} [AddCommGroup H]
    {C : Set G} {a : G} {N : Nat} {f : G →+ H}

theorem full_cut (p : Full C N) : Cutoff C 0 (max 2 N) :=
  ⟨le_max_left _ _,Nat.zero_le _,fun _ l _ r => p.high ((le_max_right _ _).trans l)
    ⟨_,by simpa only [add_zero] using r 0 p.zero⟩⟩

theorem projected (Q : Type w) [Infinite Q] [Infinite H] (i : Function.Injective f)
    (s : C.Finite) (r : a∈C) (u : Cutoff (Shift C (-a)) 0 N) :
    SumH Q (f '' C) ⊆ Scalar.Maximal (Shift C (-a)) N ∧
    SumHstar (f '' C) ⊆ Scalar.Maximal (Shift C (-a)) N := by
  have j := translate Q (s.image f) (show f a∈f '' C from ⟨a,r,rfl⟩)
  rw [j.1,j.2,shifted]
  exact upper Q i (shift_finite s _) (center r) u

theorem infinite_cyclic (Q : Type w) [Infinite Q]
    (s : C.Finite) (r : a∈C) (u : Cutoff (Shift C (-a)) 0 N) :
    SumH Q (embed G Int '' C)=Scalar.Maximal (Shift C (-a)) N ∧
    SumHstar (embed G Int '' C)=Scalar.Maximal (Shift C (-a)) N := by
  let j := embed G Int
  have k := translate Q (s.image j) (show j a∈j '' C from ⟨a,r,rfl⟩)
  rw [k.1,k.2,shifted]
  have g := Strip.modulus_zero (AddMonoidHom.snd G Int) (0,1) (show (0:Int)<1 by decide)
  have b (X : Set Nat) := pure_both Q g ((shift_finite s (-a)).image j)
    ⟨0,center r,map_zero j⟩ (map_cutoff (embed_inj G Int) (center r) u) X
  constructor <;> ext X
  · rw [(b X).1,free_map (embed_inj G Int)]
    rfl
  rw [(b X).2,free_map (embed_inj G Int)]
  rfl

theorem finite_cyclic [Infinite G] (Q : Type w) [Infinite Q]
    (s : C.Finite) (r : a∈C) (u : Cutoff (Shift C (-a)) 0 N) :
    SumH Q (embed G (Factor N) '' C)=Scalar.Maximal (Shift C (-a)) N ∧
    SumHstar (embed G (Factor N) '' C)=SumHstar C := by
  refine ⟨?_,chain_factor _ s r⟩
  let j := embed G (Factor N)
  have k := translate Q (s.image j) (show j a∈j '' C from ⟨a,r,rfl⟩)
  rw [k.1,shifted]
  obtain ⟨e,m⟩ := modulus_exists (G × Factor N)
  have g := digits (Shift C (-a)) (Nat.lt_succ_self (N*(N-2)))
  have z : 0∈j '' Shift C (-a) := ⟨0,center r,map_zero j⟩
  ext X
  have q : IndexTest (j '' Shift C (-a)) e N (X∩upto N) ↔ FreeTest (Shift C (-a)) N (X∩upto N) :=
    (g.indexed e z Set.inter_subset_right).trans (free_map (embed_inj G _))
  rw [(intrinsic Q m ((shift_finite s _).image j) z (map_cutoff (embed_inj G _) (center r) u) X).1,q]
  rfl

theorem largest [Infinite G] [Infinite H] (Q : Type w) [Infinite Q] (R : Type t) [Infinite R]
    (s : C.Finite) (r : a∈C) (u : Cutoff (Shift C (-a)) 0 N) (i : Function.Injective f) :
    SumH R (f '' C) ⊆ SumH Q (embed G (Factor N) '' C) ∧
    SumHstar (f '' C) ⊆ SumH Q (embed G (Factor N) '' C) := by
  rw [(finite_cyclic Q s r u).1]
  exact projected R i s r u

theorem stabilization [Infinite G] (Q : Type w) [Infinite Q]
    (s : C.Finite) (r : C.Nonempty) :
    ∃ m : Nat, 0<m ∧
      SumH Q (embed G (ZMod m) '' C)=SumH Q (embed G Int '' C) ∧
      SumH Q (embed G (ZMod m) '' C)=SumHstar (embed G Int '' C) ∧
      SumHstar (embed G (ZMod m) '' C)=SumHstar C := by
  obtain ⟨a,b⟩ := r
  obtain ⟨N,u⟩ := cutoff_exists (shift_finite s _) (center b) 0
  have ⟨c,d⟩ := finite_cyclic Q s b u
  have ⟨e,g⟩ := infinite_cyclic Q s b u
  exact ⟨_,Nat.pow_pos (Nat.succ_pos _),c.trans e.symm,c.trans g.symm,d⟩

#print axioms projected
#print axioms infinite_cyclic
#print axioms finite_cyclic
#print axioms largest
#print axioms stabilization
end AbelianSpectra.Auxiliary
