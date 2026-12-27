import FixedLaw

/-! The parameters of the semigroup, index set and core stay fixed.
Only the target set of successful orders depends on T.
-/
set_option autoImplicit false
namespace ProductIntersections.Encoding
open GraphCode Tag
universe v

def target (T : Family (List Nat)) (h : Nat) : Prop :=
  h = 1 ∨ h = 2 ∨ ∃ v, h = 2*num v+4 ∧ T v

variable {T : Family (List Nat)} {Q : Type v}

theorem late_request (n : Nat) : Late (target T) (2*n+3) := by
  refine ⟨by omega,?_⟩
  rintro (h|h|⟨_,h,_⟩) <;> omega

theorem late_ban {v : List Nat} (t : ¬ T v) : Late (target T) (2*num v+4) := by
  refine ⟨by omega,?_⟩
  rintro (h|h|⟨u,h,f⟩) <;> try omega
  have e := num_injective (show num v = num u by omega)
  exact t (e ▸ f)

theorem tag_path (s : Selected (target T)) : HasPath T := by
  obtain ⟨a,ht,rel⟩ := s
  have choose (n : Nat) : ∃ v, a (2*n+3) = request v ∧ v.length=n := by
    have h := ht _ (late_request n)
    cases f : a (2*n+3) with
    | request v => exact ⟨v,rfl,by rw [f,height] at h; omega⟩
    | ban j => rw [f,height] at h; omega
  let v n := (choose n).choose
  have eq (n : Nat) : a (2*n+3) = request (v n) := (choose n).choose_spec.1
  apply path_of_consistency v (fun n => (choose n).choose_spec.2)
  · intro n
    apply Classical.byContradiction
    intro bad
    have b := late_ban bad
    have h := ht _ b
    have p := rel _ _ (late_request n) b
    have g : a (2*num (v n)+4) = ban (num (v n)) := by
      cases r : a (2*num (v n)+4) with
      | request w => rw [r,height] at h; omega
      | ban j => rw [r,height] at h; rw [show j=num (v n) by omega]
    rw [eq n,g,Compatible] at p
    exact p rfl
  · intro m n
    have p := rel _ _ (late_request m) (late_request n)
    rw [eq m,eq n] at p
    exact p

def pathTag (x : Baire) (h : Nat) :=
  if h%2=1 then request (cut x ((h-3)/2)) else ban ((h-4)/2)

theorem path_tag (p : HasPath T) : Selected (target T) := by
  obtain ⟨x,w⟩ := p
  have diff (k : Nat) (b : Late (target T) k) (e : ¬ k%2=1) (n : Nat) :
      num (cut x n) ≠ (k-4)/2 := by
    intro f
    have l := b.1
    exact b.2 (.inr (.inr ⟨cut x n,by omega,w n⟩))
  refine ⟨pathTag x,?_,?_⟩
  · intro h u
    have l := u.1
    unfold pathTag
    split <;> simp only [height,length_cut] <;> omega
  · intro h k u v
    unfold pathTag
    split <;> split
    · exact coherent _ _ _
    · exact diff k v (by assumption) _
    · exact diff h u (by assumption) _
    · trivial

theorem target_iff : TagTest (target T) ↔ HasPath T := by
  constructor
  · exact fun p => tag_path (p.2.2 (.inr (.inl rfl)))
  · intro p
    refine ⟨?_,.inl rfl,fun _ => path_tag p⟩
    rintro (h|h|⟨_,h,_⟩) <;> omega

theorem path_two (q : General.InfiniteType Q) :
    General.InFamily Q fixed point (target T) ↔ HasPath T :=
  (fixed_two q).trans target_iff

theorem path_six : InFamily fixed point (target T) ↔ HasPath T :=
  fixed_six.trans target_iff

#print axioms path_two
#print axioms path_six
end ProductIntersections.Encoding
