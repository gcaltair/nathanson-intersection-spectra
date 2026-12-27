import StripCounting

/-!
# The two endpoint monoids determine the full sumset

Only a finite collection of colors modulo the endpoint is needed.
In rank one this gives an explicit threshold in terms of the two
extreme fibers and the size of the finite quotient.
-/
set_option autoImplicit false
namespace AbelianSpectra.Strip
universe u v
variable {G : Type u} [AddCommGroup G] {C : Set G} {a x : G}
  {i j k h n : Nat} {H : G →+ Int} {F : Type v} {R : G → F}

def Flip (a : G) (C : Set G) : Set G := {x | a-x ∈ C}

def Reach (C : Set G) : Set G := {x | ∃ k, x ∈ Sums C k}

theorem reversed (a : G) (s : x ∈ Sums C h) :
    h • a - x ∈ Sums (Flip a C) h := by
  induction h generalizing x with
  | zero => rw [zero_nsmul,sum_zero.mp s,sub_zero]; exact sums_zero _
  | succ k ih =>
    obtain ⟨y,v,z,w,rfl⟩ := sum_succ.mp s
    rw [succ_nsmul,show k • a+a-(y+z)=(a-y)+(k • a-z) by abel]
    exact sum_succ.mpr ⟨_,by simpa [Flip],_,ih w,rfl⟩

theorem reverse_iff (a : G) : h • a - x ∈ Sums (Flip a C) h ↔ x ∈ Sums C h := by
  refine ⟨fun r => ?_,reversed a⟩
  have f : Flip a (Flip a C) = C := by ext z; simp [Flip]
  simpa only [f,sub_sub_cancel] using reversed a r

/-- Recovery from two consecutive translates, iterated down a triangle. -/
theorem descent
    (recov : ∀ k, h ≤ k → ∀ y, y ∈ Sums C (k+1) → y+a ∈ Sums C (k+1) → y ∈ Sums C k)
    (p : ∀ i : Nat, i≤n → x+i • a ∈ Sums C (h+n)) : x ∈ Sums C h := by
  induction n with
  | zero => simpa using p 0 le_rfl
  | succ n ih =>
    apply ih
    intro i l
    refine recov _ (by omega) _ (p i (by omega)) ?_
    simpa only [succ_nsmul,add_assoc] using p (i+1) (by omega)

theorem from_ends (z : 0 ∈ C) (b : a ∈ C)
    (recov : ∀ k, h ≤ k → ∀ y, y ∈ Sums C (k+1) → y+a ∈ Sums C (k+1) → y ∈ Sums C k) :
    x ∈ Sums C h ↔ x ∈ Reach C ∧ h • a-x ∈ Reach (Flip a C) := by
  refine ⟨fun s => ⟨⟨_,s⟩,⟨_,reversed a s⟩⟩,?_⟩
  rintro ⟨⟨m,s⟩,⟨n,t⟩⟩
  have o : 0∈Flip a C := by simpa [Flip]
  apply descent (n:=m+n) recov
  intro i l
  rcases le_total i n with r|r
  · exact pad_zero z (sum_add s (sum_repeat i b)) (by omega)
  · apply pad_zero z (h:=h+i) _ (by omega)
    apply (reverse_iff a).mp
    rw [add_nsmul,show h • a+i • a-(x+i • a)=h • a-x by abel]
    exact pad_zero o t (by omega)

/-- For a height interval and finite endpoint quotient, sumset structure
stabilizes even with arbitrary finite torsion in the endpoint fibers. -/
theorem structure_theorem [Fintype F] (p : Band C a H) (ρ : Residues a H R)
    (B₀ B₁ : Finset G) (l₀ : ∀ y ∈ B₀, y∈C ∧ H y<H a)
    (l₁ : ∀ y ∈ B₁, y∈C ∧ 0<H y)
    (b : Fintype.card F < min B₀.card B₁.card + h) :
    x ∈ Sums C h ↔ x ∈ Reach C ∧ h • a-x ∈ Reach (Flip a C) :=
  from_ends p.left p.right (fun _ l _ => recover p ρ B₀ B₁ l₀ l₁ (by omega))

#print axioms descent
#print axioms structure_theorem
end AbelianSpectra.Strip
