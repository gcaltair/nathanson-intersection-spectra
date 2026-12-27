import IntegerForcing
import StripSpectra

/-!
# From finite certificates to an exact rule on all positive orders

A single verified list for each admissible pattern on 2,...,N-1 suffices
whenever every such pattern can continue with all successes from N on.
A successful N is then extended by the intrinsic criterion, and a failed
N is handled by truncation. No assumption about this extension property
is made for general cores.
-/
set_option autoImplicit false
namespace AbelianSpectra.Masks
open Defects Scalar Nathanson
universe v
variable {Q : Type v} {A : List Nat} {B N d h : Nat}
    {X Y : Set Nat} {L : List (Nat × Nat)} {T : Q → Set Int}

theorem list_cutoff (z : 0∈A) (u : d∈A) (p : 0<d)
    (g : ∀ a∈A, a≤d) (q : A.Nodup) (b : B=max 2 (d+2-A.length)) :
    Cutoff (Core A) 0 B := by
  let K := (A.map Int.ofNat).toFinset
  have s : (K:Set Int)=Core A := by
    ext x
    simp only [K,Finset.mem_coe,List.mem_toFinset,List.mem_map,Core,Set.mem_ofPred_eq]
    rfl
  have c : K.card=A.length :=
    (List.toFinset_card_of_nodup (q.map Int.ofNat_injective)).trans (List.length_map _)
  rw [←s,b,←c,show d=(d:Int).toNat from rfl]
  apply Strip.integer_cutoff (d:=(d:Int))
  · change (0:Int)∈(K:Set Int)
    rw [s]
    exact ⟨0,z,rfl⟩
  · change (d:Int)∈(K:Set Int)
    rw [s]
    exact ⟨d,u,rfl⟩
  · omega
  intro y v
  change y∈(K:Set Int) at v
  rw [s] at v
  obtain ⟨a,e,rfl⟩ := v
  have := g a e
  omega

theorem descend (z : 0∈A) (g : Check A h) (r : (⋂ q,T q)=Core A) (s : SumSpectrum T=X)
    (l : 0<h) (k : h+1 ∈ X) : h ∈ X := by
  rw [←s,spectrum_iff r]
  refine ⟨l,fun x p => has_sums.mp ?_⟩
  have b := permitted (k:=1) z r s p k
  exact Includes.out g b

def Basic (X : Set Nat) (N : Nat) :=
  0∉X ∧ 1∈X ∧ InitialTail (fun k => k∈X) N

def Covers (A : List Nat) (N : Nat) (X : Set Nat) :=
  ∃ L : List (Nat × Nat), verify A L ∧
    ∀ i, 1< i → i≤N → (i∈L.map Prod.fst ↔ i<N ∧ i∉X)

theorem complete (Q : Type v) [Infinite Q] (z : 0∈A) (t : Cutoff (Core A) 0 N)
    (a : Basic X N) (b : Covers A N X) : Both Q (Core A) X := by
  obtain ⟨L,u,p⟩ := b
  let Y := excluded {i | i∈L.map Prod.fst}
  have c : Both Q (Core A) Y := certify Q z u fun _ => Iff.rfl
  have t₁ : 1∈Y := by
    refine ⟨by decide,fun v => ?_⟩
    obtain ⟨⟨i,x⟩,e,w⟩ := List.mem_map.mp v
    change i=1 at w
    subst i
    have f := List.all_eq_true.mp u (1,x) e
    simp at f
  have lt : 2≤N := t.large
  have agr (i : Nat) (g : i<N) : i∈X ↔ i∈Y := by
    rcases i with _ | (_|i)
    · exact ⟨fun v => False.elim (a.1 v),fun v => False.elim (Nat.lt_irrefl _ v.1)⟩
    · exact ⟨fun _ => t₁,fun _ => a.2.1⟩
    change i+2∈X ↔ 0< i+2 ∧ i+2∉L.map Prod.fst
    rw [p _ (by omega) (by omega)]
    simp [g]
  by_cases w : N∈X
  · have yn : N∈Y := ⟨by omega,fun v => (Nat.lt_irrefl _ ((p N (by omega) le_rfl).mp v).1)⟩
    have eq : X∩upto N=Y∩upto N := by
      ext i
      simp only [Set.mem_inter_iff,upto,Set.mem_ofPred_eq]
      rcases lt_trichotomy i N with g|rfl|g
      · rw [agr i g]
      · simp [w,yn]
      · simp [not_le.mpr g]
    have t₂ (V : Set Nat) := pure_both Q
      (Strip.modulus_zero (AddMonoidHom.id Int) 1 (show (0:Int)<1 by decide))
      (small A) ⟨0,z,rfl⟩ t V
    have v : FreeTest (Core A) N (X∩upto N) := eq.symm ▸ ((t₂ Y).1.mp c.1).2
    exact ⟨(t₂ X).1.mpr ⟨a.2.2,v⟩,(t₂ X).2.mpr ⟨a.2.2,v⟩⟩
  have eq : X=Y∩upto (N-1) := by
    ext i
    simp only [Set.mem_inter_iff,upto,Set.mem_ofPred_eq]
    rcases lt_or_ge i N with g|g
    · simp [agr i g,show i≤N-1 by omega]
    exact ⟨fun q => False.elim (w (a.2.2 N i le_rfl g q)),fun q => False.elim (by omega)⟩
  rw [eq]
  exact Both.shorten c z (by omega)

theorem rule (Q : Type v) [Infinite Q] (z : 0∈A) (t : Cutoff (Core A) 0 N) (X : Set Nat)
    (P : Prop) (need : ∀ T : Q → Set Int, (⋂ q,T q)=Core A → SumSpectrum T=X → P)
    (give : Basic X N → P → Covers A N X) :
    (X∈SumH Q (Core A) ↔ Basic X N ∧ P) ∧
    (X∈SumHstar (Core A) ↔ Basic X N ∧ P) := by
  have q := pure_both Q
    (Strip.modulus_zero (AddMonoidHom.id Int) 1 (show (0:Int)<1 by decide))
    (small A) ⟨0,z,rfl⟩ t X
  have i : X∈SumH Q (Core A) ↔ Basic X N ∧ P := by
    constructor
    · intro b
      obtain ⟨e,_,w,_⟩ := q.1.mp b
      obtain ⟨T,_,r,s⟩ := b
      exact ⟨⟨fun v => w.1 ⟨v,Nat.zero_le _⟩,w.2.1.1,e⟩,need T r s⟩
    exact fun ⟨a,p⟩ => (complete Q z t a (give a p)).1
  exact ⟨i,q.2.trans (q.1.symm.trans i)⟩

#print axioms list_cutoff
#print axioms descend
#print axioms complete
#print axioms rule
end AbelianSpectra.Masks
