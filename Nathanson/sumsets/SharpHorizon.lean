import SingleFailure

/-!
# Exact last return from failure to success

In the absence of a scalar obstruction, a return from d to d+1 is
possible exactly when the core has a hole at d. At its last possible
order this hole can be the only failed order. Thus the intrinsic
horizon is optimal, even for the largest attainable family.
-/
set_option autoImplicit false
namespace AbelianSpectra.Single
open Scalar Nathanson Auxiliary
universe u v
variable {G : Type u} [AddCommGroup G] {Q : Type v} {C : Set G} {A : Q → Set G}
    {T : Nat → Set G} {e h d N : Nat} {x : G} {X : Set Nat}

def Until (d : Nat) := {h | 0<h ∧ h≠d ∧ h≤d+1}
def Returns (P : Set (Set Nat)) (d : Nat) := ∃ X∈P, d∉X ∧ d+1∈X
def Permanent (P : Set (Set Nat)) (N : Nat) := ∀ X∈P, InitialTail (fun h => h∈X) N

theorem Hole.high (z : 0∈C) (g : Hole C d x) : x∈Sums C (d+1) := by
  simpa only [add_zero] using g.absorb 0 z

theorem Hole.allowed (z : 0∈C) (l : 1<d) (g : Hole C d x) (a : Neutral C e) :
    Allowed C e d x := by
  let D := Indexed.Span C ∩ multiples G e
  have p : x∈Indexed.Span C := ⟨_,g.high z⟩
  have u : e • x∈Indexed.Span C := by
    clear a
    induction e with
    | zero => rw [zero_nsmul]; exact ⟨_,sums_zero _⟩
    | succ n ih => rw [succ_nsmul]; exact Indexed.span_add ih p
  have v : 0∈D := ⟨⟨_,sums_zero _⟩,0,nsmul_zero _⟩
  have k : e • x ∈ D := ⟨u,x,rfl⟩
  exact sum_mono (pad_zero v (sum_one.mpr k) l.le) (fun _ t => ⟨.inl (a t),t.2⟩)

theorem Hole.top (g : Hole C d x) (r : ∀ i, d< i → ∀ y, ¬Hole C i y) (l : 1<d) :
    Good C d x := by
  refine ⟨g,?_⟩
  by_contra b
  refine r (d+d) (by omega) (x+x) ⟨b,?_⟩
  intro c t
  have a := g.extend (g.absorb c t)
  rw [←add_assoc x x c,←Nat.add_assoc] at a
  exact a.resolve_right fun p => by have := p.1; omega

theorem Hole.short (g : Hole C d x) (l : 1<d) {U : Nat → Set G}
    (s : ∀ k, U k⊆Extra C d x k) {y : G} (p : Gen U 0 ∅ h y) (w : h≤d+1) :
    y∈Extra C d x h := by
  induction p with
  | zero => exact .inl (sums_zero _)
  | given t => exact s _ t
  | scalar r => exact r.elim
  | @add i j y z _ _ a b =>
    rcases a (by omega) with u|⟨rfl,rfl⟩ <;> rcases b (by omega) with v|⟨rfl,rfl⟩
    · exact .inl (sum_add u v)
    · rw [add_comm y z,Nat.add_comm]
      exact g.extend u
    · exact g.extend v
    omega

theorem Hole.until_test (z : 0∈C) (l : 1<d) (g : Hole C d x) :
    FreeTest C (d+1) (Until d) := by
  let w i := if i=d then x else 0
  have one : 1∈Until d := ⟨by omega,by omega,by omega⟩
  have which {i} (r : Below (Until d) i) (t : 1< i) (u : i∉Until d) : i=d := by
    obtain ⟨j,a,b⟩ := r
    exact Classical.byContradiction fun h => u ⟨by omega,h,b.trans a.2.2⟩
  have a : w d=x := ite_eq_left rfl
  have p : w∈Picks C (Until d) (d+1) := by
    refine ⟨fun t => Nat.lt_irrefl 0 t.1,one,?_,?_,?_⟩
    · intro i
      by_cases q : i=d
      · rw [q,a]
        exact g.high z
      rw [show w i=0 from ite_eq_right q]
      exact pad_zero z (sums_zero _) (Nat.zero_le _)
    · exact fun i h => ite_eq_right (by omega)
    intro i r t u
    rw [which r t u,a]
    exact g.gap
  have sub (i : Nat) : Seed C (Until d) w i⊆Extra C d x i := by
    rintro _ ⟨r,⟨rfl,b⟩|⟨t,u,rfl⟩⟩
    · exact .inl (sum_one.mpr b)
    exact .inr ⟨which r t u,by rw [which r t u,a]⟩
  exact ⟨w,p,fun _ h _ b => (g.short l sub b h.2.2).resolve_right fun v => h.2.1 v.1⟩

theorem adjacent (l : 1<d) (a : (⋂ i, A i)=C) (r : SumSpectrum A=X)
    (t : d∉X) (u : d+1∈X) : ∃ x, Hole C d x := by
  obtain ⟨w,p,k,c⟩ := required a r
  have s := k d (show w d∈Requests C X w d from .inr ⟨l,t,rfl⟩)
  exact ⟨_,p.outside d l t,fun y b => c _ u (fun i =>
    sum_add (s i) (sum_one.mpr (Set.mem_iInter.mp (a.symm ▸ b) i)))⟩

theorem local_iff [Infinite G] (Q : Type v) [Infinite Q]
    (m : Modulus G e) (s : C.Finite) (z : 0∈C) (a : Neutral C e) (l : 1<d) :
    (Returns (SumH Q C) d ↔ ∃ x, Hole C d x) ∧
    (Returns (SumHstar C) d ↔ ∃ x, Hole C d x) := by
  have b : Until d⊆upto (d+1) := fun _ t => t.2.2
  have u : d∉Until d := fun p => p.2.1 rfl
  have v : d+1∈Until d := ⟨by omega,by omega,le_rfl⟩
  constructor
  · refine ⟨?_,fun ⟨_,g⟩ => ⟨_,(finite_two Q m s z b).mpr
      (a.indexed.mpr (g.until_test z l)),u,v⟩⟩
    rintro ⟨X,⟨_,_,p,r⟩,i,j⟩
    exact adjacent l p r i j
  refine ⟨?_,fun ⟨_,g⟩ => ⟨_,(finite_six m s z b).mpr
    (a.chain.mpr (g.until_test z l)),u,v⟩⟩
  rintro ⟨X,⟨_,_,p,r⟩,i,j⟩
  exact adjacent l p r i j

theorem permanent_iff {P : Set (Set Nat)} :
    Permanent P N ↔ ∀ h, N≤h → ¬ Returns P h := by
  refine ⟨?_,?_⟩
  · rintro p h l ⟨X,t,i,j⟩
    exact i (p X t _ _ l (by omega) j)
  intro r X g i j l b p
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le b
  induction k with
  | zero => exact p
  | succ k ih =>
    apply ih (by omega)
    exact Classical.byContradiction fun a => r (i+k) (by omega) ⟨X,g,a,p⟩

theorem cutoff_iff (l : 2≤N) : Cutoff C 0 N ↔ ∀ i, N≤ i → ¬ ∃ x, Hole C i x := by
  refine ⟨?_,fun r => ⟨l,Nat.zero_le _,?_⟩⟩
  · rintro t i a ⟨x,g⟩
    exact g.gap (t.recover i a x g.absorb)
  intro i b x s
  exact Classical.byContradiction fun u => r _ b ⟨_,u,s⟩

theorem optimal [Infinite G] (Q : Type v) [Infinite Q]
    (m : Modulus G e) (s : C.Finite) (z : 0∈C) (a : Neutral C e) (l : 2≤N) :
    (Permanent (SumH Q C) N ↔ Cutoff C 0 N) ∧
    (Permanent (SumHstar C) N ↔ Cutoff C 0 N) := by
  rw [permanent_iff,permanent_iff,cutoff_iff l]
  exact ⟨forall_congr' fun i => forall_congr' fun b =>
    not_congr (local_iff Q m s z a (show 1< i by omega)).1,
    forall_congr' fun i => forall_congr' fun b =>
    not_congr (local_iff Q m s z a (show 1< i by omega)).2⟩

theorem extremal [Infinite G] (Q : Type v) [Infinite Q]
    (m : Modulus G e) (s : C.Finite) (z : 0∈C) (a : Neutral C e)
    (l : 1<d) (t : Cutoff C 0 (d+1)) (p : ¬ Cutoff C 0 d) :
    Except d∈SumHstar C ∧ Except d∈SumH Q C ∧
      ∃ x, ∃ L : Nat → Set G, Strict L ∧ Common L = Extra C d x ∧
        (⋂ i, L i)=C ∧ SumSpectrum L=Except d := by
  have b : ∃ x, Hole C d x := by
    by_contra r
    apply p
    apply (cutoff_iff l).mpr
    intro i k
    rcases k.eq_or_lt with rfl|q
    · exact r
    exact (cutoff_iff (by omega)).mp t _ q
  obtain ⟨x,g⟩ := b
  have w := g.top (fun i q y j => j.gap (t.recover _ q y j.absorb)) l
  have k := g.allowed z l a
  have v := w.chain m s ⟨_,z⟩ l k
  have test := intrinsic Q m s z t (Except d)
  obtain ⟨u,h⟩ := test.2.mp v
  exact ⟨v,test.1.mpr ⟨u,to_index h⟩,x,w.realize m s ⟨_,z⟩ l k⟩

#print axioms local_iff
#print axioms optimal
#print axioms extremal
end AbelianSpectra.Single
