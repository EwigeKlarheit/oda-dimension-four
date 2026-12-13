import M286

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

/-- Explicit statement reducing all assumptions to finite half-space/vertex data and active rows, without relying on named smoothness or decomposition predicates. -/
theorem oda_four_explicit 
    (hn : V.Nonempty) (row:I→L4→+ℤ) (ht:I→ℤ)
    (exactH : ∀ x : Fin 4 → ℝ, x ∈ convexHull ℝ (embed4 '' (V : Set (Fin 4 → ℤ))) ↔ ∀ i, 
         (∑ j, (row i (Pi.single j 1):ℝ)*x j) ≤ ht i)
    (touch : ∀ i, ∃ v:V,row i v=ht i)
    (edge:V→I→L4) 
    (dual:∀(v:V) i,row i v=ht i → row i (edge v i)= -1)
    (off:∀(v:V) i j,row i v=ht i → row j v=ht j →i≠j → row i (edge v j)=0)
    (sep:∀v:V,∀x:Fin 4→ℝ,(∀ i,row i v=ht i → (∑ j,(row i (Pi.single j 1):ℝ)*x j)=0) → x=0):
    ∀ k : ℕ, 0 < k → ∀ z : Fin 4 → ℤ,
        embed4 z ∈ (fun p : Fin 4 → ℝ => (k : ℝ) • p) ''
          convexHull ℝ (embed4 '' (V : Set (Fin 4 → ℤ))) →
        ∃ l : List (Fin 4 → ℤ), l.length = k ∧ (∀ x ∈ l, embed4 x ∈
          convexHull ℝ (embed4 '' (V : Set (Fin 4 → ℤ)))) ∧ l.sum = z := by
  let S:Smooth V I := ⟨hn,row,ht,exactH,touch,edge,dual,off,sep⟩
  simpa [IDP, Site, hull] using S.integer_decomposition

end Oda.Concrete.Smooth

