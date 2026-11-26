module TT.Telescope where

open import OpsNotation
open import TT.Syntax
open import TT.Ops

data Telescope : (Γ Δ : Ctx) → Set where
  𝟙 : {Γ : Ctx} → Telescope Γ Γ
  _,_ : {Γ Δ : Ctx} → Telescope Γ Δ → (A : Typ Δ) → Telescope Γ (Δ , A)

record Extendable (F : Ctx → Set) : Set where
  field
    _⧺_ : {Γ Δ : Ctx} → F Γ → Telescope Γ Δ → F Δ

open Extendable {{...}} public

tele-ops : {knd : OpKnd} {Γ Δ : Ctx} → Ops knd Γ → Telescope Γ Δ → Ops knd Δ

instance
  denote-tele-ops : {knd : OpKnd} → Extendable (Ops knd)
  _⧺_ ⦃ denote-tele-ops ⦄ = tele-ops

{-# DISPLAY tele-ops = _⧺_ #-}

tele-ops σ 𝟙        = σ
tele-ops σ (te , A) = σ ⧺ te , A

ops-telescope : {knd : OpKnd} {Γ Δ : Ctx} (te : Telescope Γ Δ) (σ : Ops knd Γ) → Telescope (Γ [ σ ]) (Δ [ σ ⧺ te ])

instance
  denote-ops-telescope : {knd : OpKnd} {Γ Δ : Ctx} → OpsNotation (Telescope Γ Δ) (λ _ → Ops knd Γ) (λ te σ → Telescope (Γ [ σ ]) (Δ [ σ ⧺ te ]))
  _[_] ⦃ denote-ops-telescope ⦄ = ops-telescope

{-# DISPLAY ops-telescope = _[_] #-}

ops-telescope 𝟙        σ = 𝟙
ops-telescope (te , A) σ = te [ σ ] , A [ σ ⧺ te ]
