import BorelCoding

/-!
An analytic upper bound for both questions on any countable semigroup.
No effectiveness of the operation or of the prescribed subset is assumed.
-/
set_option autoImplicit false
namespace ProductIntersections.Encoding
universe u v

theorem nat_inf : General.InfiniteType Nat := by
  intro F
  obtain ⟨z,_,t⟩ := General.infinite_range (f:=id) (fun _ _ e => e) F
  exact ⟨z,trivial,t⟩

variable {α : Type u} {f : α → Nat}

theorem countable_covered (j : Function.Injective f) (C : Family α) : Covered C := by
  classical
  let L (n : Nat) := if h : ∃ a, f a = n then [h.choose] else []
  refine ⟨L,fun a _ => ⟨f a,?_⟩⟩
  have e : ∃ b, f b = f a := ⟨a,rfl⟩
  unfold L
  rw [dite_eq_left e,j e.choose_spec]
  simp

def readA (f : α → Nat) (y : Baire) (q : Nat) (a : α) := bits y (code q (f a))

theorem code_family (j : Function.Injective f) (A : Nat → Family α) :
    ∃ y, readA f y = A := by
  classical
  let y : Baire := fun n => if ∃ q a, code q (f a) = n ∧ A q a then 1 else 0
  refine ⟨y,funext fun q => funext fun a => propext ?_⟩
  unfold readA bits y
  split
  · rename_i h
    obtain ⟨r,b,e,t⟩ := h
    obtain ⟨rfl,h⟩ := code_inj e
    obtain rfl := j h
    exact ⟨fun _ => t,fun _ => Nat.one_ne_zero⟩
  · rename_i no
    exact ⟨fun h => False.elim (h rfl),fun t => False.elim (no ⟨q,a,rfl,t⟩)⟩

theorem family_projection (j : Function.Injective f)
    {P : Baire → (Nat → Family α) → Prop}
    (b : Borel (fun w => P (left w) (readA f (right w)))) :
    Analytic (fun x => ∃ A, P x A) := by
  apply b.both.1.project.congr
  intro x
  simp only [left_join,right_join]
  constructor
  · rintro ⟨y,t⟩
    exact ⟨_,t⟩
  · rintro ⟨A,t⟩
    obtain ⟨y,rfl⟩ := code_family j A
    exact ⟨y,t⟩

theorem word_observable (j : Function.Injective f) (op : Law α) (n q : Nat) (a : α) :
    Borel (fun w => Word op (readA f (right w) q) n a) := by
  apply Borel.any (General.listCode_inj j)
  intro L
  apply (Borel.const (L.length=n)).and'
  apply (Borel.const (Value op L a)).and'
  apply Borel.all j
  intro z
  exact (Borel.const (z ∈ L)).imp (Borel.bit (2*code q (f z)+1))

theorem observable (j : Function.Injective f) (op : Law α) (C : Family α) :
    Borel (fun w => General.Realizes op C (bits (left w)) (readA f (right w))) := by
  have core : Borel (fun w => ∀ z, C z ↔ ∀ q, readA f (right w) q z) :=
    Borel.all j fun z => (Borel.const (C z)).iff'
      (.every fun q => Borel.bit (2*code q (f z)+1))
  have rows : Borel (fun w => ∀ h, bits (left w) h ↔ 0 < h ∧
      ∀ a, Word op C h a ↔ ∀ q, Word op (readA f (right w) q) h a) :=
    Borel.every fun h => (Borel.bit (2*h)).iff' ((Borel.const (0<h)).and'
      (.all j fun a => (Borel.const (Word op C h a)).iff'
        (.every fun q => word_observable j op h q a)))
  exact (core.and' rows).congr fun _ =>
    ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.core,h.orders⟩⟩

theorem chain_observable (j : Function.Injective f) :
    Borel (fun w => Asymptotic (readA f (right w))) := by
  have b (q : Nat) (z : α) : Borel (fun w => readA f (right w) q z) :=
    Borel.bit (2*code q (f z)+1)
  have d : Borel (fun w => Decreasing (readA f (right w))) :=
    .every fun i => .every fun k => (Borel.const (i≤k)).imp
      (.all j fun z => (b k z).imp (b i z))
  exact d.and' (.every fun q => .union fun k => (Borel.const (q≤k)).and'
    (.any j fun z => (b k z).and' (b (k+1) z).compl))

theorem upper_two {Q : Type v} (j : Function.Injective f)
    (q : General.InfiniteType Q) (m : SemigroupOn α) (C : Family α) :
    SpectrumAnalytic (General.InFamily Q m C) := by
  let P (x : Baire) (A : Nat → Family α) :=
    Unbounded (fun z => ¬ C z) ∧ General.Realizes m.op C (bits x) A
  have b : Borel (fun w => P (left w) (readA f (right w))) :=
    (Borel.const _).and' (observable j m.op C)
  apply (family_projection j (P:=P) b).congr
  intro x
  change (∃ A, P x A) ↔ General.InFamily Q m C (bits x)
  rw [General.countable_core q nat_inf (countable_covered j C)]
  constructor
  · rintro ⟨_,c,r⟩
    exact r.extend nat_inf c
  · rintro ⟨A,v,r⟩
    exact ⟨A,General.complement_infinite v r,r⟩

theorem upper_six (j : Function.Injective f) (m : SemigroupOn α) (C : Family α) :
    SpectrumAnalytic (InFamily m C) := by
  let P (x : Baire) (A : Nat → Family α) :=
    Asymptotic A ∧ General.Realizes m.op C (bits x) A
  have b : Borel (fun w => P (left w) (readA f (right w))) :=
    (chain_observable j).and' (observable j m.op C)
  apply (family_projection j (P:=P) b).congr
  intro x
  constructor
  · rintro ⟨A,c,r⟩
    exact ⟨A,original_chain.mpr c,fun z => (r.core z).symm,r.orders⟩
  · rintro ⟨A,c,r,e⟩
    exact ⟨A,original_chain.mp c,fun z => (r z).symm,e⟩

#print axioms upper_two
#print axioms upper_six
end ProductIntersections.Encoding
