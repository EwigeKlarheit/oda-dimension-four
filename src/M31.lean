import M30

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.White
open OdaXII Matrix
variable {α : Type*} {X : α → L4} {P : Fin 4 → α} {x y : L4} {i j : Fin 4} {a b : α}

def frame (X:α→L4) (P:Fin 4→α) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j=>X (P j) i
def vol (X:α→L4) (P:Fin 4→α) := (frame X P).det
def num (X:α→L4) (P:Fin 4→α) := (frame X P).cramer

/-- Empty lattice configuration on the affine plane of homogeneous height one. -/
structure Cloud (X:α→L4) : Prop where
  ht : ∀a,X a 0=1
  barrier : ∀x:L4,x 0=1 → ∃n:L4→+ℤ,∃a:α, n (X a)≤n x ∧ ∀b,b≠a→n (X b)<n (X a)
  full : ∀x:L4,x 0=1→∃a,∀j,X a j≡x j [ZMOD 2]

structure Peak (X:α→L4) (P:Fin 4→α) : Prop extends Cloud X where
  pos : 0<vol X P
  best : ∀Q:Fin 4→α,|vol X Q|≤vol X P

theorem maxFrame [Fintype α] (P:Fin 4→α) (hp:vol X P≠0) (H:Cloud X) :
    ∃Q,Peak X Q:=by
  classical
  obtain ⟨Q, _,h⟩:=Finset.exists_max_image Finset.univ (fun Q=>|vol X Q|) ⟨P,Finset.mem_univ _⟩
  have ha:=lt_of_lt_of_le (abs_pos.mpr hp) (h P (Finset.mem_univ _))
  have hm (W) := h W (Finset.mem_univ _)
  by_cases hq:0<vol X Q
  · rw [abs_of_pos hq] at hm;exact ⟨Q,H,hq,hm⟩
  have e:vol X (Q ∘ Equiv.swap 0 1)= -vol X Q:=by
    change ((frame X Q)ᵀ.submatrix (Equiv.swap 0 1) id)ᵀ.det=_
    rw [det_transpose,det_permute,Equiv.Perm.sign_swap (by decide : (0:Fin 4)≠1),det_transpose]
    simp [vol]
  rw[abs_of_nonpos (le_of_not_gt hq)] at hm ha
  exact ⟨_,H,by rwa[e],by rwa[e]⟩

end Oda.Concrete.White

