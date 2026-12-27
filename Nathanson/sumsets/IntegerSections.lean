import IntegerComplexity

/-!
The exceptional orders 4n+11 (requests) and 4j+9 (bans) are disjoint.
Fixing an arbitrary subset of the latter gives a section in the former.
-/
set_option autoImplicit false
namespace IntegerEncoding
open ProductIntersections.Encoding
open ProductIntersections.GraphCode (Late)
open Tag

abbrev Bits := Nat → Prop

def tests (B F : Bits) (h : Nat) :=
  (∀ n, h=2*(n+1)+3 → ¬ F n) ∧ (∀ j, h=2*j+4 → ¬ B j)

def orders (B F : Bits) := stretch (tests B F)

def Trace (B F : Bits) :=
  ∃ x : Baire, ∀ n, F n → ¬ B (num (cut x (n+1)))

variable {B F : Bits} {n j : Nat}

theorem requested (p : F n) : Late (tests B F) (2*(n+1)+3) :=
  ⟨by omega,fun g => g.1 n rfl p⟩

theorem banned (p : B j) : Late (tests B F) (2*j+4) :=
  ⟨by omega,fun g => g.2 j rfl p⟩

theorem either_test {h : Nat} (p : Late (tests B F) h) :
    (∃ n, F n ∧ h=2*(n+1)+3) ∨ ∃ j, B j ∧ h=2*j+4 := by
  apply Classical.byContradiction
  intro u
  exact p.2 ⟨fun n e f => u (.inl ⟨n,f,e⟩),fun j e b => u (.inr ⟨j,b,e⟩)⟩

theorem orders_formula (B F : Bits) (h : Nat) :
    orders B F h ↔ 0<h ∧ (∀ n, h=4*n+11 → ¬ F n) ∧ (∀ j, h=4*j+9 → ¬ B j) := by
  constructor
  · rintro ⟨p,q⟩
    exact ⟨p,fun n e => (q (2*(n+1)+3) (by omega) (by omega)).1 n rfl,
      fun j e => (q (2*j+4) (by omega) (by omega)).2 j rfl⟩
  · rintro ⟨p,f,b⟩
    exact ⟨p,fun i _ e => ⟨fun n k => f n (by omega),fun j k => b j (by omega)⟩⟩

theorem combine_strings (v : Nat → List Nat) (len : ∀ n, F n → (v n).length=n+1)
    (ok : ∀ n, F n → ¬ B (num (v n)))
    (rel : ∀ n m, F n → F m → Consistent (v n) (v m)) : Trace B F := by
  classical
  let x : Baire := fun i => if p : ∃ n, F n ∧ i<n+1 then ev (v p.choose) i else 0
  refine ⟨x,fun n b => ?_⟩
  have h : Agree (n+1) x (ev (v n)) := by
    intro i e
    have p : ∃ n, F n ∧ i<n+1 := ⟨n,b,e⟩
    unfold x
    rw [dite_eq_left p]
    exact rel _ _ p.choose_spec.1 b i (by rw [len _ p.choose_spec.1]; exact p.choose_spec.2)
      (by rwa [len _ b])
  have k : cut (ev (v n)) (n+1) = v n := by simpa only [len n b] using cut_ev (v n)
  rw [cut_congr h,k]
  exact ok n b

theorem trace_of_selected (p : Selected (tests B F)) : Trace B F := by
  obtain ⟨a,l,k⟩ := p
  have q (n : Nat) : ∃ v, F n → a (2*(n+1)+3)=request v ∧ v.length=n+1 := by
    by_cases e : F n
    · have u := l _ (requested e)
      cases f : a (2*(n+1)+3) with
      | request v => exact ⟨v,fun _ => ⟨rfl,by rw [f,height] at u; omega⟩⟩
      | ban j => rw [f,height] at u; omega
    exact ⟨[],fun u => False.elim (e u)⟩
  let v n := (q n).choose
  have t (n : Nat) (e : F n) : a (2*(n+1)+3)=request (v n) := ((q n).choose_spec e).1
  apply combine_strings v (fun n f => ((q n).choose_spec f).2)
  · intro n g b
    have u := l _ (banned b)
    have h := k _ _ (requested g) (banned b)
    have f : a (2*num (v n)+4)=ban (num (v n)) := by
      cases r : a (2*num (v n)+4) with
      | request w => rw [r,height] at u; omega
      | ban j => rw [r,height] at u; rw [show j=num (v n) by omega]
    rw [t n g,f,Compatible] at h
    exact h rfl
  · intro n m g f
    have h := k _ _ (requested g) (requested f)
    rw [t n g,t m f] at h
    exact h

theorem selected_of_trace (p : Trace B F) : Selected (tests B F) := by
  obtain ⟨x,w⟩ := p
  have a (n : Nat) : pathTag x (2*(n+1)+3)=request (cut x (n+1)) := by
    unfold pathTag
    rw [ite_eq_left (by omega),show (2*(n+1)+3-3)/2=n+1 by omega]
  have b (j : Nat) : pathTag x (2*j+4)=ban j := by
    unfold pathTag
    rw [ite_eq_right (by omega),show (2*j+4-4)/2=j by omega]
  have ne (n j : Nat) (f : F n) (u : B j) : num (cut x (n+1)) ≠ j :=
    fun g => w n f (g ▸ u)
  refine ⟨pathTag x,?_,?_⟩
  · intro h g
    rcases either_test g with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> simp only [a,b,height,length_cut]
  · intro h k g t
    rcases either_test g with ⟨n,f,rfl⟩|⟨j,u,rfl⟩ <;>
      rcases either_test t with ⟨m,q,rfl⟩|⟨i,d,rfl⟩ <;> simp only [a,b,Compatible]
    · exact coherent _ _ _
    · exact ne _ _ f d
    · exact ne _ _ q u

theorem section_test : Good (orders B F) ↔ Trace B F :=
  stretch_iff.trans ⟨trace_of_selected,selected_of_trace⟩

#print axioms orders_formula
#print axioms section_test
end IntegerEncoding
