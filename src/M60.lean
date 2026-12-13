import M59

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.White
open OdaXII Matrix
variable {α : Type*} {X : α → L4} {P : Fin 4 → α} {x y : L4} {i j : Fin 4} {a b : α}

theorem equal_minor (hp:Raw X P) (hq:Raw X (Function.update P i a)) :
    num X P (X a) i = vol X P ∨ num X P (X a) i = -vol X P:=by
  apply Int.natAbs_eq_natAbs_iff.mp
  apply Int.natAbs_eq_of_dvd_dvd _ (hp _ _)
  have he:=hq (X (P i)) i
  rw[num_replace,Function.update_idem,Function.update_eq_self] at he
  rwa[num_replace]

def Distinct (P:Fin 4→α) := P 0≠P 1 ∧ P 1≠P 2 ∧ P 0≠P 2

theorem Cloud.new_point (H:Cloud X) {n:L4→+ℤ} (h:IsLabel X n P) (hd:Distinct P)
    (ha:n (X a)=0) (he:∀k:Fin 4,k≠3→a≠P k)
    (hi:i≠3) :
    num X P (X a) i=vol X P ∨ num X P (X a) i= -vol X P:=by
  have hp:=H.independent h hd.1 hd.2.1 hd.2.2
  apply equal_minor (H.raw h hp)
  let Q:=Function.update P i a
  have hh:IsLabel X n Q:=by
    intro j
    by_cases e:j=i
    · simp[Q,e,ha,hi]
    simpa [Q,e] using h j
  have hh' : Distinct Q:=by
    have aux (j k:Fin 4) (gj:j≠3) (gk:k≠3) (hj:P j≠P k) : Q j≠Q k:=by
      have nk:j≠k:=by intro e;rw [e] at hj;contradiction
      by_cases j₁:j=i
      · rw[show Q j=a by simp[Q,j₁],show Q k=P k by simp[Q,show k≠i from j₁ ▸ nk.symm]]
        exact he k gk
      by_cases k₁:k=i
      · simpa [Q,k₁,j₁] using (he j gj).symm
      simpa [Q,j₁,k₁] using hj
    exact ⟨aux 0 1 (by decide) (by decide) hd.1, aux 1 2 (by decide) (by decide) hd.2.1,
      aux 0 2 (by decide) (by decide) hd.2.2⟩
  exact H.raw hh (H.independent hh hh'.1 hh'.2.1 hh'.2.2)

end Oda.Concrete.White

