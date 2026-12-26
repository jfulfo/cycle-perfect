#!/bin/bash
sed 's/^/.\/tune21.sh /' $1 | tr '\n' '\0' | xargs -0 -P $2 -I{} bash -c '{}'
