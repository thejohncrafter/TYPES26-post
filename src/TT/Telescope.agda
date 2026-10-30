module TT.Telescope where

open import OpsNotation
open import TT.Syntax
open import TT.Ops

data Telescope : (Γ Δ : Ctx) → Set where
  𝟙 : {Γ : Ctx} → Telescope Γ Γ
  _,_ : {Γ Δ : Ctx} → Telescope Γ Δ → (A : Typ Δ) → Telescope Γ (Δ , A)

record Extendable (F : Ctx → Set) : Set where
  field
    tele : {Γ Δ : Ctx} → Telescope Γ Δ → F Γ → F Δ

open Extendable {{...}} public

tele-ops : {knd : OpKnd} {Γ Δ : Ctx} → Telescope Γ Δ → Ops knd Γ → Ops knd Δ

instance
  denote-tele-ops : {knd : OpKnd} → Extendable (Ops knd)
  tele ⦃ denote-tele-ops ⦄ = tele-ops

{-# DISPLAY tele-ops = tele #-}

tele-ops 𝟙        σ = σ
tele-ops (te , A) σ = tele te σ , A

ops-telescope : {knd : OpKnd} {Γ Δ : Ctx} (te : Telescope Γ Δ) (σ : Ops knd Γ) → Telescope (Γ [ σ ]) (Δ [ tele te σ ])

instance
  denote-ops-telescope : {knd : OpKnd} {Γ Δ : Ctx} → OpsNotation (Telescope Γ Δ) (λ _ → Ops knd Γ) (λ te σ → Telescope (Γ [ σ ]) (Δ [ tele te σ ]))
  _[_] ⦃ denote-ops-telescope ⦄ = ops-telescope

{-# DISPLAY ops-telescope = _[_] #-}

ops-telescope 𝟙        σ = 𝟙
ops-telescope (te , A) σ = te [ σ ] , A [ tele te σ ]
