module index where

open import OpsNotation
open import TT.Syntax
open import TT.Ops
open import TT.Typing

open import TT.HEqLemmas
open import TT.Telescope
open import TT.OpsChain

open import TT.SyntacticLemmas.GenericLemma
open import TT.SyntacticLemmas

open import TT.OpsAdmissibility

module Examples-Minimal (Γ : Ctx) (Γ⊢ : Γ ⊢) where
  identity-typ : Typ Γ
  identity-typ = Π U (Π (E (` U z)) (E (` U (s z))))

  identity-trm : Trm Γ
  identity-trm = ƛ U ((Π (E (` U z)) (E (` U (s z))))) (ƛ (E (` U z)) ((E (` U (s z)))) (` (E (` U (s z))) z))

  Γ,U⊢   : Γ , U ⊢
  Γ,U⊢U  : Γ , U ⊢ U
  Γ,U⊢Ez : Γ , U ⊢ E (` U z)

  Γ,U⊢ = [,] Γ⊢ ([U] Γ⊢)
  Γ,U⊢U = [U] Γ,U⊢
  Γ,U⊢Ez = [E] Γ,U⊢ ([`] Γ,U⊢ Γ,U⊢U (refl Γ,U⊢ Γ,U⊢U))

  Γ,U,Ez⊢    : Γ , U , E (` U z) ⊢
  Γ,U,Ez⊢U   : Γ , U , E (` U z) ⊢ U
  Γ,U,Ez⊢Esz : Γ , U , E (` U z) ⊢ E (` U (s z))

  Γ,U,Ez⊢ = [,] Γ,U⊢ Γ,U⊢Ez
  Γ,U,Ez⊢U = [U] Γ,U,Ez⊢
  Γ,U,Ez⊢Esz = [E] Γ,U,Ez⊢ ([`] Γ,U,Ez⊢ Γ,U,Ez⊢U (refl Γ,U,Ez⊢ Γ,U,Ez⊢U))

  identity-typing : Γ ⊢ identity-trm ∷ identity-typ
  identity-typing = [ƛ] Γ⊢ ([U] Γ⊢) ([Π] Γ,U⊢ Γ,U⊢Ez Γ,U,Ez⊢Esz) ([ƛ] Γ,U⊢ Γ,U⊢Ez Γ,U,Ez⊢Esz ([`] Γ,U,Ez⊢ Γ,U,Ez⊢Esz (refl Γ,U,Ez⊢ Γ,U,Ez⊢Esz)))
