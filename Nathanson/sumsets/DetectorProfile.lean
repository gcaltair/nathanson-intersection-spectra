import DetectorPowers

/-!
# Exact spectrum of the test semigroup

A failure at n+2 means that one and the same label j is offered by
every member. The final equivalence does not refer to any product.
-/
set_option autoImplicit false
namespace Nathanson.Detector
open Item Token
universe v
variable {V J : Type} {r : Rules V J} {A : Set (Item r)} {n : Nat} {k : Nat × J}
  {L : List (Token V J)} {Q : Type v} {B : Q → Set (Item r)} {x : Item r}

def Fires (r : Rules V J) (U : Set V) (k : Nat × J) : Prop :=
  (∃ v ∈ U, r.single k.1 k.2 v) ∨ ∃ v ∈ U, ∃ w ∈ U, r.pair k.1 k.2 v w

theorem from_word (e : Term r L k) (b : k.1+2≤L.length)
    (s : Offers A L) : Fires r (pool A) k := by
  cases e with
  | @single n j v p => exact .inl ⟨v,s _ (by simp),p⟩
  | @two j v w p => exact .inr ⟨v,s _ (by simp),w,s _ (by simp),p⟩
  | @more n j v w p => exact .inr ⟨v,s _ (by simp),w,s _ (by simp),p⟩
  | backup => simp at b; omega

theorem use_letters (s : core r ⊆ A) (p : ∀ v, atom v ∈ L → v∈pool A) : Offers A L := by
  intro a h
  cases a with
  | atom v => exact p v h
  | ask | gate | back | pad => exact s (nonatom (by simp))

theorem to_word (s : core r ⊆ A) (f : Fires r (pool A) k) :
    ∃ L, Term r L k ∧ L.length=k.1+2 ∧ Offers A L := by
  rcases k with ⟨n,j⟩
  rcases f with ⟨v,t,g⟩|⟨v,t,w,z,g⟩
  · refine ⟨_,.single g,by simp,use_letters s ?_⟩
    intro w m
    simp at m
    exact m.symm ▸ t
  cases n with
  | zero =>
    refine ⟨_,.two g,rfl,use_letters s ?_⟩
    intro u m
    simp at m
    exact m.elim (fun p => p.symm ▸ t) (fun p => p.symm ▸ z)
  | succ n =>
    refine ⟨_,.more g,by simp,use_letters s ?_⟩
    intro u m
    simp at m
    exact m.elim (fun p => p.symm ▸ t) (fun p => p.symm ▸ z)

theorem at_degree (s : core r ⊆ A) (d : k.1=n) :
    prize k ∈ power A (n+2) ↔ Fires r (pool A) k := by
  subst n
  constructor
  · intro p
    obtain ⟨L,t,u⟩ := read_product p (by simp)
    have w := norm_prize u
    exact from_word w t.len (t.full (le_antisymm t.len w.size))
  · intro f
    obtain ⟨L,w,l,z⟩ := to_word s f
    have p := by_letters z (by omega)
    rwa [l,norm_eq w] at p

theorem core_avoids (r : Rules V J) (d : k.1=n) :
    prize k ∉ power (core r) (n+2) := by
  intro h
  rcases (at_degree (Set.Subset.refl _) d).mp h with ⟨v,t,_⟩|⟨v,t,_⟩ <;>
    exact no_atom _ _ t

theorem extra_word (p : x ∈ power A (n+2)) (d : x ∉ power (core r) (n+2)) :
    ∃ L, L.length=n+2 ∧ Offers A L ∧ norm r L=x := by
  have nd : x≠dead := by rintro rfl; exact d (dead_power r (n+1))
  obtain ⟨L,t,u⟩ := read_product p nd
  have a := norm_valid (r:=r) (L:=L) (fun q => nd (u.symm.trans q))
  rcases lt_or_eq_of_le t.len with l|l
  · apply False.elim
    apply d
    rw [←u]
    by_cases e : Terminal r L
    · obtain ⟨j,s⟩ := e
      rw [norm_eq s]
      exact lower_prize _ (by omega) (l.trans_le s.size)
    exact proper_short a e (by omega) l
  exact ⟨_,l.symm,t.full l,u⟩

theorem common_extra (q₀ : Q) (c : (⋂ q, B q) = core r)
    (p : ∀ q, x ∈ power (B q) (n+2)) (d : x ∉ power (core r) (n+2)) :
    ∃ k, x = prize k ∧ k.1=n := by
  cases x with
  | dead => exact False.elim (d (dead_power r (n+1)))
  | prize k =>
    obtain ⟨L,b,_,e⟩ := extra_word (p q₀) d
    refine ⟨k,rfl,?_⟩
    have l := (norm_prize e).size
    by_contra m
    exact d (lower_prize r (by omega) (by omega))
  | raw a W =>
    have f (q : Q) : (a::W).length=n+2 ∧ Offers (B q) (a::W) ∧ norm r (a::W)=raw a W := by
      obtain ⟨L,b,g,h⟩ := extra_word (p q) d
      rw [←norm_raw h]
      exact ⟨b,g,h⟩
    have o : Offers (core r) (a::W) := by
      intro v t
      rw [←c]
      exact Set.mem_iInter.mpr fun q => (f q).2.1 v t
    obtain ⟨b,_,e⟩ := f q₀
    have u := by_letters o (by omega)
    rw [b,e] at u
    exact False.elim (d u)

theorem power_mono {q : Q} (s : A ⊆ B q) (h : Nat) : power A h ⊆ power (B q) h := by
  intro x t
  exact (as_power _ _ _).mpr (((as_power _ _ _).mp t).mono (fun _ u => s u))

theorem contains_core (c : (⋂ q, B q)=core r) (q : Q) : core r ⊆ B q :=
  fun _ b => Set.mem_iInter.mp (c.symm ▸ b) q

theorem missed (q₀ : Q) (c : (⋂ q, B q)=core r) (n : Nat) :
    n+2 ∉ Spectrum B ↔ ∃ k, k.1=n ∧ ∀ q, Fires r (pool (B q)) k := by
  change ¬(0<n+2 ∧ power (⋂ q, B q) (n+2) = ⋂ q, power (B q) (n+2)) ↔ _
  rw [c]
  constructor
  · intro bad
    have no : ¬(⋂ q, power (B q) (n+2)) ⊆ power (core r) (n+2) := by
      intro h
      exact bad ⟨by omega,Set.Subset.antisymm (Set.subset_iInter
        (fun q => power_mono (B:=B) (q:=q) (contains_core c q) _)) h⟩
    obtain ⟨x,g,d⟩ := Set.not_subset.mp no
    have t := Set.mem_iInter.mp g
    obtain ⟨k,rfl,a⟩ := common_extra q₀ c t d
    exact ⟨k,a,fun q => (at_degree (contains_core c q) a).mp (t q)⟩
  · rintro ⟨k,e,o⟩ ⟨_,f⟩
    apply core_avoids r e
    rw [f]
    exact Set.mem_iInter.mpr fun q => (at_degree (contains_core c q) e).mpr (o q)

theorem failure (q₀ : Q) (c : (⋂ q, B q)=core r) (n : Nat) :
    n+2 ∉ Spectrum B ↔ ∃ j : J, ∀ q, Fires r (pool (B q)) (n,j) := by
  rw [missed q₀ c n]
  constructor
  · rintro ⟨⟨i,j⟩,e,g⟩
    change i=n at e
    exact ⟨j,e ▸ g⟩
  rintro ⟨j,f⟩
  exact ⟨(n,j),rfl,f⟩

#print axioms common_extra
#print axioms failure
end Nathanson.Detector
