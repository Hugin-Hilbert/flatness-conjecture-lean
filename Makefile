SHELL := /bin/bash
export LEAN_NUM_THREADS ?= 3
.PHONY: all prepare lean audit check replay paper check-paper

all: check check-paper

prepare:
	python3 vendor/qe/prepare.py

lean: prepare
	lake build

audit: lean
	lake env lean scripts/Audit.lean

check: audit

replay: lean
	lake env lean --run scripts/Replay.lean

paper:
	mkdir -p .build/en
	cd paper && latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=../.build/en flatness-order.tex
	cp .build/en/flatness-order.pdf paper/

check-paper: paper
	python3 scripts/check_paper.py
