#!/bin/bash
sed 's/^/.\/lev.sh /' $1 | tr '\n' '\0' | xargs -0 -P $2 -I{} bash -c '{}'
