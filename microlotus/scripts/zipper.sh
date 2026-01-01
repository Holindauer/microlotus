#!/bin/bash

for f in *.bin; do
  zip "${f%.bin}.zip" "$f"
done
