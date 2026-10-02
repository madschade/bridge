# Bidding-system language and compiler: `just bid <recipe>`, e.g. `just bid install`
mod bid

# List every recipe, including each module's
default:
    @just --list --list-submodules
