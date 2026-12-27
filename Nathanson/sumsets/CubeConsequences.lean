import CubeSpectrum

/-!
# Nonclosure under intersection and a sharp ternary constraint

For this family of integer cores every union is legal if the family is nonempty.
A nonempty intersection is legal exactly when it passes the three-coordinate
test at d, d+1, T. All one- and two-coordinate projections can agree with
legal spectra without the spectrum itself being legal.
-/
set_option autoImplicit false
namespace AbelianSpectra.Cube
open Scalar Nathanson Auxiliary
universe v
variable {d n : Nat} {X Y : Set Nat} {P : Set (Set Nat)}

theorem Law.cut (a : Law d X) (p : 1 ≤ n) : Law d (X∩upto n) := by
  refine ⟨fun t => a.zero t.1,⟨a.one,p⟩,?_,?_,?_⟩
  · intro i j b c z
    exact ⟨a.tail i j b c z.1,c.trans z.2⟩
  · intro i j b c t f z
    exact a.jumps i j b c t (fun u => f ⟨u,c.le.trans z.2⟩) z.1
  intro u
  have l : T d ≤ n := u.2
  exact (a.cross u.1).imp (fun e => ⟨e,show d ≤ n by unfold T at l; omega⟩)
    (fun e => ⟨e,show d+1 ≤ n by unfold T at l; omega⟩)

theorem Law.union (s : P.Nonempty) (a : ∀ X∈P, Law d X) : Law d (⋃₀ P) := by
  obtain ⟨Y,w⟩ := s
  refine ⟨?_,Set.mem_sUnion.mpr ⟨_,w,(a _ w).one⟩,?_,?_,?_⟩
  · intro u
    obtain ⟨X,b,c⟩ := Set.mem_sUnion.mp u
    exact (a _ b).zero c
  · intro i j l r z
    obtain ⟨X,b,c⟩ := Set.mem_sUnion.mp z
    exact Set.mem_sUnion.mpr ⟨_,b,(a _ b).tail i j l r c⟩
  · intro i j l r t f z
    obtain ⟨X,b,c⟩ := Set.mem_sUnion.mp z
    exact (a _ b).jumps i j l r t (fun e => f (Set.mem_sUnion.mpr ⟨_,b,e⟩)) c
  intro u
  obtain ⟨X,b,c⟩ := Set.mem_sUnion.mp u
  exact ((a _ b).cross c).imp (fun e => Set.mem_sUnion.mpr ⟨_,b,e⟩)
    (fun e => Set.mem_sUnion.mpr ⟨_,b,e⟩)

theorem Law.intersection (s : P.Nonempty) (a : ∀ X∈P, Law d X) :
    Law d (⋂₀ P) ↔ (T d∈⋂₀ P → d∈⋂₀ P ∨ d+1∈⋂₀ P) := by
  refine ⟨Law.cross,?_⟩
  intro u
  obtain ⟨Y,w⟩ := s
  refine ⟨fun v => (a _ w).zero (Set.mem_sInter.mp v _ w),
    Set.mem_sInter.mpr fun X b => (a _ b).one,?_,?_,u⟩
  · intro i j l r z
    exact Set.mem_sInter.mpr fun X b => (a _ b).tail i j l r (Set.mem_sInter.mp z _ b)
  intro i j l r t f z
  by_contra q
  apply f
  exact Set.mem_sInter.mpr fun X b => Classical.byContradiction fun e =>
    q ((a _ b).jumps i j l r t e (Set.mem_sInter.mp z _ b))

theorem left_only (hd : 2 ≤ d) : Law d (Auxiliary.Except d) := by
  unfold Auxiliary.Except
  refine ⟨by simp,by simp; omega,?_,?_,?_⟩
  · intro i j l _ _
    unfold T at l
    exact ⟨by omega,by omega⟩
  · intro i j l _ _ f _
    exact .inl (Classical.byContradiction fun p => f ⟨by omega,p⟩)
  exact fun _ => .inr ⟨by omega,by omega⟩

theorem right_only (hd : 2 ≤ d) : Law d (Auxiliary.Except (d+1)) := by
  unfold Auxiliary.Except
  refine ⟨by simp,by simp; omega,?_,?_,?_⟩
  · intro i j l _ _
    unfold T at l
    exact ⟨by omega,by omega⟩
  · intro i j l _ _ f _
    exact .inr (Classical.byContradiction fun p => f ⟨by omega,p⟩)
  exact fun _ => .inl ⟨by omega,by omega⟩

def gapPair (d : Nat) := (Auxiliary.Except d)∩(Auxiliary.Except (d+1))

theorem three_out (hd : 2 ≤ d) : Law d (gapPair d ∩ Auxiliary.Except (T d)) := by
  refine ⟨fun z => (left_only hd).zero z.1.1,⟨⟨(left_only hd).one,(right_only hd).one⟩,
    by unfold Auxiliary.Except T; simp; omega⟩,?_,?_,?_⟩
  · intro i j l _ _
    unfold T at l ⊢
    exact ⟨⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩,⟨by omega,by omega⟩⟩
  · intro i j l r b f _
    by_contra p
    exact f ⟨⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩,⟨by omega,by omega⟩⟩
  exact fun u => (u.2.2 rfl).elim

/-- There is one obstruction, and it is genuinely ternary. -/
def Witness (P : Set (Set Nat)) (W : Set Nat) :=
  W∉P ∧ (∃ A∈P, ∃ B∈P, A∩B=W) ∧
    ∀ i j : Nat, ∃ Y∈P, (i∈Y ↔ i∈W) ∧ (j∈Y ↔ j∈W)

theorem pairwise (hd : 2 ≤ d) :
    Witness {X | Law d X} (gapPair d) := by
  have v : T d∈gapPair d := by
    unfold T
    exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩
  refine ⟨fun p => ?_,⟨_,left_only hd,_,right_only hd,rfl⟩,?_⟩
  · exact (Law.cross p v).elim (fun e => e.1.2 rfl) (fun e => e.2.2 rfl)
  intro i j
  by_cases a : i=d ∨ j=d
  · by_cases b : i=d+1 ∨ j=d+1
    · refine ⟨_,three_out hd,?_,?_⟩ <;>
        simp only [gapPair,Auxiliary.Except,Set.mem_inter_iff,Set.mem_ofPred_eq,T] <;> omega
    refine ⟨_,left_only hd,?_,?_⟩ <;>
      simp only [gapPair,Auxiliary.Except,Set.mem_inter_iff,Set.mem_ofPred_eq] <;> omega
  refine ⟨_,right_only hd,?_,?_⟩ <;>
    simp only [gapPair,Auxiliary.Except,Set.mem_inter_iff,Set.mem_ofPred_eq] <;> omega

theorem pairwise_cut (hd : 2 ≤ d) (b : T d ≤ n) :
    Witness {X | Law d X ∧ X.Finite} (gapPair d ∩ upto n) := by
  have t : 1 ≤ n := by unfold T at b; omega
  have v : T d∈gapPair d ∩ upto n :=
    ⟨by unfold T; exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩,b⟩
  have c {A} (p : Law d A) : Law d (A∩upto n) ∧ (A∩upto n).Finite :=
    ⟨p.cut t,(upto_fin _).subset Set.inter_subset_right⟩
  refine ⟨fun p => ?_,⟨_,c (left_only hd),_,c (right_only hd),?_⟩,?_⟩
  · exact (p.1.cross v).elim (fun e => e.1.1.2 rfl) (fun e => e.1.2.2 rfl)
  · ext i
    simp only [Set.mem_inter_iff,gapPair]
    tauto
  intro i j
  obtain ⟨Y,g,u,w⟩ := (pairwise hd).2.2 i j
  exact ⟨_,c g,and_congr_left' u,and_congr_left' w⟩

theorem nonclosure (Q : Type v) [Infinite Q] (hd : 2 ≤ d)
    (p : P=SumH Q (core d) ∨ P=SumHstar (core d)) :
    Witness P (gapPair d) ∧
      Witness {X | X∈P ∧ X.Finite} (gapPair d ∩ upto (T d)) := by
  obtain ⟨i,j⟩ := classification Q hd
  have r : P={X | Law d X} := p.elim (fun g => g.trans i) (fun g => g.trans j)
  rw [r]
  exact ⟨pairwise hd,pairwise_cut hd le_rfl⟩

theorem eight_points (Q : Type v) [Infinite Q]
    (p : P=SumH Q ({0,1,7,8,26,27,33,34} : Set Int) ∨ P=SumHstar ({0,1,7,8,26,27,33,34} : Set Int)) :
    Witness P (gapPair 2) ∧ Witness {X | X∈P ∧ X.Finite} {1,4,5} := by
  have a : core 2={0,1,7,8,26,27,33,34} := by
    rw [←vertices_eq]
    ext x
    simp only [vertices,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton,
      Set.mem_insert_iff,Set.mem_singleton_iff]
    rfl
  have b : gapPair 2∩upto (T 2)={1,4,5} := by
    ext x
    simp only [gapPair,Auxiliary.Except,T,upto,Set.mem_inter_iff,Set.mem_ofPred_eq,
      Set.mem_insert_iff,Set.mem_singleton_iff]
    omega
  rw [←a] at p
  rw [←b]
  exact nonclosure Q (by decide) p

#print axioms Law.intersection
#print axioms nonclosure
#print axioms eight_points
end AbelianSpectra.Cube
