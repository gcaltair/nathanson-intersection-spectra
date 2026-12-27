import StripOptimal
import Mathlib.Data.ZMod.Basic

/-!
# A sharp rank-one example with two points in each endpoint fiber

For a cyclic group of order m ≥ 4 the core {0,1} × {0,1} has endpoint
quotient of size m. The two permitted blocks of orders are [1,m-2]
and [m-1,∞). In each one the successes form an arbitrary initial segment,
subject to order 1 being successful. The uniform bound m-1 is attained.
-/
set_option autoImplicit false
namespace AbelianSpectra.Strip.Cyclic
open Scalar Nathanson Optimal
universe v
variable {m h N : Nat} {x : Int × ZMod m} {X : Set Nat}

def box (m h : Nat) : Set (Int × ZMod m) :=
  {x | ∃ i j : Nat, i≤h ∧ j≤h ∧ x=((i:Int),(j:ZMod m))}

def core (m : Nat) := box m 1

theorem zero (m : Nat) : 0∈core m := ⟨0,0,by omega,by omega,by simp; rfl⟩
theorem first (m : Nat) : ((1:Int),(0:ZMod m))∈core m :=
  ⟨1,0,le_rfl,by omega,by simp⟩
theorem second (m : Nat) : ((0:Int),(1:ZMod m))∈core m :=
  ⟨0,1,by omega,le_rfl,by simp⟩
theorem both (m : Nat) : ((1:Int),(1:ZMod m))∈core m :=
  ⟨1,1,le_rfl,le_rfl,by simp⟩

theorem finite (m : Nat) : (core m).Finite := by
  refine (finite_mix (fun a b : Nat => ((a:Int),(b:ZMod m))) (upto_fin 1)
    (upto_fin 1)).subset ?_
  rintro _ ⟨i,j,u,v,rfl⟩
  exact ⟨i,u,j,v,rfl⟩

theorem sums (m h : Nat) : Sums (core m) h=box m h := by
  induction h with
  | zero =>
    ext x
    rw [sum_zero]
    constructor
    · rintro rfl
      exact ⟨0,0,le_rfl,le_rfl,by simp; rfl⟩
    rintro ⟨i,j,u,v,rfl⟩
    simp only [Nat.eq_zero_of_le_zero u,Nat.eq_zero_of_le_zero v,Nat.cast_zero]
    rfl
  | succ k ih =>
    ext x
    rw [sum_succ,ih]
    constructor
    · rintro ⟨_,⟨i,j,u,v,rfl⟩,_,⟨p,q,l,b,rfl⟩,rfl⟩
      exact ⟨i+p,j+q,by omega,by omega,by simp [Prod.mk_add_mk]⟩
    rintro ⟨i,j,u,v,rfl⟩
    let a := min i 1
    let b := min j 1
    refine ⟨_,⟨a,b,min_le_right _ _,min_le_right _ _,rfl⟩,_,
      ⟨i-a,j-b,by unfold a; omega,by unfold b; omega,rfl⟩,?_⟩
    rw [Prod.mk_add_mk,←Nat.cast_add,←Nat.cast_add,
      show a+(i-a)=i by unfold a; omega,show b+(j-b)=j by unfold b; omega]

theorem sums_iff [NeZero m] :
    x∈Sums (core m) h ↔ 0≤x.1 ∧ x.1≤h ∧ x.2.val≤h := by
  rw [sums]
  constructor
  · rintro ⟨i,j,u,v,rfl⟩
    refine ⟨by simp,by simpa,?_⟩
    exact (ZMod.val_natCast _ _).le.trans ((Nat.mod_le _ _).trans v)
  rintro ⟨p,l,q⟩
  exact ⟨x.1.toNat,x.2.val,by omega,q,Prod.ext (by simp [p]) (by simp)⟩

theorem tail [NeZero m] (p : m-1≤h) (l : 0≤x.1) (u : x.1≤h) :
    x∈Sums (core m) h :=
  sums_iff.mpr ⟨l,u,by have := ZMod.val_lt x.2; omega⟩

theorem step [NeZero m] (u : h+1<m-1)
    (q : ∀ c∈core m, x+c∈Sums (core m) (h+1)) : x∈Sums (core m) h := by
  have p := q 0 (zero m)
  rw [add_zero,sums_iff] at p
  have w := (sums_iff.mp (q _ (first m))).2.1
  rw [Prod.fst_add] at w
  refine sums_iff.mpr ⟨p.1,by simp only at w; omega,?_⟩
  have v := (sums_iff.mp (q _ (second m))).2.2
  have g : ((x.2.val+1:Nat):ZMod m)=x.2+1 := by
    rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val]
  change (x.2+1).val≤h+1 at v
  rw [←g,ZMod.val_natCast_of_lt (by omega)] at v
  omega

theorem ranks (Q : Type v) [Infinite Q] [NeZero m] (p : 3≤m) :
    SumH Q (core m)=Rule (core m) (m-1) ∧ SumHstar (core m)=Rule (core m) (m-1) := by
  let B₀ : Finset (Int × ZMod m) := {(0,0),(0,1)}
  let B₁ : Finset (Int × ZMod m) := {(1,0),(1,1)}
  have d : (0:ZMod m)≠1 := by
    intro e
    have u := congrArg ZMod.val e
    have g : (1:ZMod m).val=1 := by
      simpa using ZMod.val_natCast_of_lt (by omega : 1<m)
    rw [ZMod.val_zero,g] at u
    omega
  have a : B₀.card=2 := Finset.card_pair_eq_two_iff.mpr fun s => d (congrArg Prod.snd s)
  have b : B₁.card=2 := Finset.card_pair_eq_two_iff.mpr fun s => d (congrArg Prod.snd s)
  refine rank_one_rule Q (finite m) (zero m) (first m) Int.one_pos ?_ B₀ B₁ ?_ ?_
    (by omega) ?_
  · rintro _ ⟨i,j,u,_,rfl⟩
    exact ⟨by simp,by simpa⟩
  · intro y v
    simp only [B₀,Finset.mem_insert,Finset.mem_singleton] at v
    rcases v with rfl|rfl
    · exact ⟨zero m,Int.one_pos⟩
    exact ⟨second m,Int.one_pos⟩
  · intro y v
    simp only [B₁,Finset.mem_insert,Finset.mem_singleton] at v
    rcases v with rfl|rfl
    · exact ⟨first m,Int.one_pos⟩
    exact ⟨both m,Int.one_pos⟩
  · rw [a,b,ZMod.card]
    change 1*m<min 2 2+(m-1)
    omega

theorem descend_block [NeZero m] {Q : Type v} {A : Q → Set (Int × ZMod m)}
    (c : (⋂ q,A q)=core m) {i j : Nat} (p : 1≤ i) (l : i≤j) (v : j<m-1)
    (g : j∈SumSpectrum A) : i∈SumSpectrum A := by
  induction j, l using Nat.le_induction with
  | base => exact g
  | succ j w ih =>
    apply ih (by omega)
    rw [spectrum_iff c] at g ⊢
    refine ⟨by omega,fun y t => step v (fun z u => g.2 ?_)⟩
    intro a
    exact sum_add (t a) (sum_one.mpr (Set.mem_iInter.mp (c.symm ▸ u) a))

theorem feasible [NeZero m] (p : 3≤m) (g : X∈Divided (m-1)) : X∈Rule (core m) (m-1) := by
  obtain ⟨u,v,l,s⟩ := g
  let y : Int × ZMod m := (0,↑(m-1:Nat))
  have ht : y.1=0 := rfl
  have val : y.2.val=m-1 := ZMod.val_natCast_of_lt (by omega)
  have member : y∈Sums (core m) (m-1) := tail le_rfl (by omega) (by omega)
  let w := fun h : Nat => if h≤m-1 then y else 0
  let Y := X∩upto (m-1)
  have e : w∈Picks (core m) Y (m-1) := by
    refine ⟨fun b => u b.1,⟨v,show 1≤m-1 by omega⟩,?_,?_,?_⟩
    · intro i
      unfold w
      split
      · exact member
      exact pad_zero (zero m) (sums_zero _) (Nat.zero_le _)
    · intro i b
      exact ite_eq_right b.not_ge
    rintro i ⟨j,a,t⟩ _ d
    have b : j≤m-1 := a.2
    have k : i≠j := fun q => d (q.symm ▸ a)
    intro h
    rw [show w i=y from ite_eq_left (by omega)] at h
    have := (sums_iff.mp h).2.2
    omega
  refine ⟨s,w,e,?_⟩
  intro h a x t
  have b : h≤m-1 := a.2
  rcases lt_or_eq_of_le b with c|c
  · refine Gen.in_set (Gen.transport (V:=Sums (core m)) t ?_)
      (fun _ => Set.Subset.rfl) (Set.empty_subset _)
    rintro i d _ ⟨_,⟨rfl,f⟩|⟨q,z,_⟩⟩
    · exact sum_one.mpr f
    exact False.elim (z ⟨l i h q.le d c a.1,d.trans b⟩)
  have height : ∀ i z, Gen (Seed (core m) Y w) 0 ∅ i z →
      0≤z.1 ∧ z.1≤ i := by
    intro i z g
    induction g with
    | zero => simp
    | @given i z f =>
      rcases f.2 with ⟨rfl,⟨j,k,d,_,rfl⟩⟩|⟨_,_,rfl⟩
      · exact ⟨by simp,by simpa⟩
      unfold w
      split
      · exact ⟨by omega,by omega⟩
      simp
    | scalar d => exact d.elim
    | add _ _ q r =>
      rw [Prod.fst_add]
      omega
  have q := height _ _ t
  exact tail c.ge q.1 q.2

theorem complete (Q : Type v) [Infinite Q] (p : 3≤m) :
    SumH Q (core m)=Divided (m-1) ∧ SumHstar (core m)=Divided (m-1) := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨u,v⟩ := ranks Q p
  have e : Rule (core m) (m-1)=Divided (m-1) := by
    refine Set.Subset.antisymm ?_ (fun _ g => feasible p g)
    intro X g
    have r : X∈SumH Q (core m) := u.symm ▸ g
    obtain ⟨A,_,b,rfl⟩ := r
    obtain ⟨_,q,_⟩ := g.2
    exact ⟨fun h => q.1 ⟨h,Nat.zero_le _⟩,q.2.1.1,fun _ _ => descend_block b,g.1⟩
  exact ⟨u.trans e,v.trans e⟩

theorem sharp (Q : Type v) [Infinite Q] (p : 4≤m) :
    except (m-2)∈SumH Q (core m) ∧ except (m-2)∈SumHstar (core m) := by
  obtain ⟨u,v⟩ := complete Q (m:=m) (by omega)
  have e : except (m-2)∈Divided (m-1) := by
    refine ⟨fun g => Nat.lt_irrefl _ g.1,⟨Nat.one_pos,by omega⟩,?_,?_⟩
    · rintro _ _ a b c ⟨_,f⟩
      exact ⟨a,by omega⟩
    exact fun _ _ _ _ _ => ⟨by omega,by omega⟩
  exact ⟨u.symm ▸ e,v.symm ▸ e⟩

#print axioms sums
#print axioms ranks
#print axioms complete
#print axioms sharp
end AbelianSpectra.Strip.Cyclic
