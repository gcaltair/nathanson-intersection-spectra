import ScalarTruncate
import ExplicitBound

/-!
# Stop at the first full sumset

If (N+1)C = NC and the finite core contains zero, the first N answers
and the initial-segment rule on the tail suffice in both questions.
No condition N ≥ e or comparison with the size of eG is required.
-/
set_option autoImplicit false
namespace AbelianSpectra.Scalar
open Indexed Nathanson
universe u v
variable {G : Type u} [AddCommGroup G] {Q : Type v} {C D : Set G}
    {A : Q → Set G} {X Y : Set Nat} {e h N : Nat} {w : Nat → G}
    {U : Nat → Set G} {x : G}

structure Full (C : Set G) (N : Nat) : Prop where
  zero : 0∈C
  first : 1≤N
  cover : Span C ⊆ Sums C N

theorem full_iff (z : 0∈C) (n : 1≤N) :
    Full C N ↔ Sums C (N+1) = Sums C N := by
  constructor
  · intro t
    exact Set.Subset.antisymm (fun _ s => t.cover ⟨_,s⟩) (fun _ s => pad_zero z s (by omega))
  exact fun h => ⟨z,n,Explicit.span_of_stop z h.subset⟩

theorem finite_full (f : C.Finite) (z : 0∈C) (d : (Span C).Finite) :
    Full C (max 1 (d.toFinset.card-1)) := by
  let N := max 1 (d.toFinset.card-1)
  refine ⟨z,le_max_left _ _,?_⟩
  by_contra no
  have t := Explicit.growing f z no
  have a : (sums_finite f (N+1)).toFinset.card ≤ d.toFinset.card :=
    Finset.card_le_card fun _ h => d.mem_toFinset.mpr
      ⟨_,(sums_finite f _).mem_toFinset.mp h⟩
  unfold N at a
  omega

theorem Full.high (a : Full C N) (l : N≤h) : Span C ⊆ Sums C h :=
  fun _ s => pad_zero a.zero (a.cover s) l

theorem Full.tail (a : Full C N) (p : (⋂ q, A q)=C) (t : SumSpectrum A=X) :
    InitialTail (fun i => i∈X) N := by
  subst X
  have r : ∀ q, 0∈A q := Set.mem_iInter.mp (p.symm ▸ a.zero)
  intro i j ni ij x
  change j∈SumSpectrum A at x
  rw [spectrum_iff p] at x ⊢
  exact ⟨a.first.trans ni,fun _ b => a.high ni ⟨j,x.2 fun q => pad_zero (r q) (b q) ij⟩⟩

theorem same_below (t : InitialTail (fun i => i∈X) N)
    (l : Below X h) (g : h∉X) : Below (X ∩ upto N) h ∧ h<N := by
  obtain ⟨k,p,d⟩ := l
  have i : h<N := Nat.lt_of_not_ge fun x => g (t _ _ x d p)
  refine ⟨?_,i⟩
  rcases le_total k N with b|b
  · exact ⟨_,⟨p,b⟩,d⟩
  exact ⟨_,⟨t _ _ le_rfl b p,Nat.le_refl N⟩,i.le⟩

theorem picks_long (t : InitialTail (fun i => i∈X) N)
    (p : w∈Picks C (X ∩ upto N) N) : w∈Picks C X N := by
  refine ⟨fun c => p.1 ⟨c,Nat.zero_le _⟩,p.2.1.1,p.2.2.1,p.2.2.2.1,?_⟩
  intro i l h g
  exact p.2.2.2.2 _ (same_below t l g).1 h (fun s => g s.1)

omit [AddCommGroup G] in
theorem seed_same (t : InitialTail (fun i => i∈X) N) (p : 1∈X ∩ upto N) :
    Seed C X w=Seed C (X ∩ upto N) w := by
  funext i
  ext y
  constructor
  · rintro ⟨l,⟨rfl,b⟩|⟨h,g,e⟩⟩
    · exact ⟨⟨1,p,le_rfl⟩,.inl ⟨rfl,b⟩⟩
    exact ⟨(same_below t l g).1,.inr ⟨h,fun s => g s.1,e⟩⟩
  rintro ⟨⟨k,g,v⟩,d|⟨h,n,e⟩⟩
  · exact ⟨⟨k,g.1,v⟩,.inl d⟩
  exact ⟨⟨k,g.1,v⟩,.inr ⟨h,fun s => n ⟨s,v.trans g.2⟩,e⟩⟩

theorem seed_in_span (p : w∈Picks C Y N) (h : Nat) : Seed C Y w h ⊆ Span C := by
  rintro _ ⟨_,⟨_,r⟩|⟨_,_,rfl⟩⟩
  · exact letter r
  exact ⟨N,p.2.2.1 h⟩

theorem span_fits (e : Nat) (p : w∈Picks C Y N) :
    Fits e (Seed C Y w) (Span C ∩ multiples G e) := by
  have o : (0:G)∈Span C ∩ multiples G e := ⟨⟨0,sums_zero _⟩,0,nsmul_zero e⟩
  refine ⟨Set.inter_subset_right,?_⟩
  intro h x r
  have l : 1≤h := by
    rcases r.2 with ⟨i,_⟩|⟨i,_⟩ <;> omega
  have u : e • x∈Span C := by
    clear o
    induction e with
    | zero => rw [zero_nsmul]; exact ⟨_,sums_zero _⟩
    | succ n ih => rw [succ_nsmul]; exact span_add ih (seed_in_span p _ r)
  exact pad_zero o (sum_one.mpr ⟨u,x,rfl⟩) l

theorem Gen.in_span (r : Gen U e D h x) (u : ∀ i, U i ⊆ Span C) (d : D ⊆ Span C) :
    x ∈ Span C := by
  induction r with
  | zero => exact ⟨_,sums_zero _⟩
  | given p => exact u _ p
  | scalar p => exact d p
  | add _ _ a b => exact span_add a b

theorem Gen.early (r : Gen U e D h x) (l : h<e) (D' : Set G) : Gen U e D' h x := by
  induction r with
  | zero => exact .zero
  | given p => exact .given p
  | scalar => omega
  | add _ _ a b => exact .add (a (by omega)) (b (by omega))

theorem Gen.pad (r : Gen U e D h x) (z : 0∈U 1) (l : h≤N) : Gen U e D N x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction k with
  | zero => exact r
  | succ k ih =>
    have q := Gen.add ih (Gen.given z)
    rwa [add_zero] at q

#print axioms full_iff
#print axioms finite_full
#print axioms span_fits
end AbelianSpectra.Scalar
