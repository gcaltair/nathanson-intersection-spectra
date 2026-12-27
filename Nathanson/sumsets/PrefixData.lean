import IndexedSpectra

/-! Finite prefixes of Baire space and compatible strings. -/
set_option autoImplicit false
namespace ProductIntersections.Encoding

abbrev Baire := Nat → Nat

def cut (x : Baire) (n : Nat) : List Nat := (List.range n).map x
def ev (v : List Nat) (i : Nat) : Nat := v[i]?.getD 0
def Agree (n : Nat) (x y : Baire) : Prop := ∀ i, i < n → x i = y i

@[simp] theorem length_cut (x : Baire) (n : Nat) : (cut x n).length = n := by simp [cut]
theorem ev_cut {n i : Nat} (x : Baire) (h : i < n) : ev (cut x n) i = x i := by
  simp [cut,ev,List.getElem?_range h]

theorem cut_congr {n : Nat} {x y : Baire} (h : Agree n x y) : cut x n = cut y n := by
  apply List.ext_getElem (by simp)
  intro i u v
  simp only [length_cut] at u
  simp [cut,h i u]

@[simp] theorem cut_ev (v : List Nat) : cut (ev v) v.length = v := by
  apply List.ext_getElem (by simp)
  intro i _ h
  simp [cut,ev,List.getElem?_eq_getElem h]

theorem agree_of_cut {n : Nat} {x y : Baire} (e : cut x n = cut y n) : Agree n x y := by
  intro i h
  rw [← ev_cut x h,← ev_cut y h,e]

def Consistent (p q : List Nat) : Prop :=
  ∀ i, i < p.length → i < q.length → ev p i = ev q i

theorem coherent (x : Baire) (m n : Nat) : Consistent (cut x m) (cut x n) := by
  intro i u v
  simp only [length_cut] at u v
  rw [ev_cut x u,ev_cut x v]

def num : List Nat → Nat := General.listCode id

theorem num_injective : Function.Injective num :=
  General.listCode_inj (fun _ _ e => e)

def HasPath (T : Family (List Nat)) : Prop := ∃ x : Baire, ∀ n, T (cut x n)

theorem path_of_consistency {T : Family (List Nat)} (v : Nat → List Nat)
    (len : ∀ n, (v n).length=n) (ok : ∀ n, T (v n))
    (rel : ∀ n m, Consistent (v n) (v m)) : HasPath T := by
  let x : Baire := fun i => ev (v (i+1)) i
  refine ⟨x,fun n => ?_⟩
  have h : Agree n x (ev (v n)) := by
    intro i u
    exact rel (i+1) n i (by simp [len]) (by rwa [len])
  have k : cut (ev (v n)) n = v n := by simpa only [len] using cut_ev (v n)
  rw [cut_congr h,k]
  exact ok n

#print axioms path_of_consistency
end ProductIntersections.Encoding
